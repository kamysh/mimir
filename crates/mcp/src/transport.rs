//! McpRuntime: ordered input draining and cleanup-gated cancellation.
use mimir_core::{
    db::{ConnectionTasks, ReleasedConnections},
    json_input::RequestJson,
};
use serde_json::Value;
use std::{
    collections::VecDeque,
    future::Future,
    io,
    os::{fd::AsFd, unix::fs::FileTypeExt},
};
use tokio::io::{unix::AsyncFd, AsyncBufReadExt, AsyncRead, BufReader, Interest};

pub(super) struct ReplyChannel(Option<AsyncFd<std::fs::File>>);

impl ReplyChannel {
    pub(super) fn stdout() -> io::Result<Self> {
        Self::new(std::fs::File::from(
            std::io::stdout().as_fd().try_clone_to_owned()?,
        ))
    }

    fn new(file: std::fs::File) -> io::Result<Self> {
        // A regular file has no receiving peer to disconnect, and epoll cannot
        // register one. Pipes/sockets instead notify on the actual peer loss.
        let metadata = file.metadata()?;
        if metadata.is_file() || metadata.file_type().is_char_device() {
            return Ok(Self(None));
        }
        // SAFETY: this owned File stays open and is never replaced or exposed
        // mutably for the lifetime of the private AsyncFd wrapper.
        // Register writes as well: kqueue reports a lost reader as write EOF,
        // while epoll reports EPIPE as an error. Clear ordinary writable
        // readiness and wait for the next OS event; never poll on a timer.
        let channel =
            unsafe { AsyncFd::register_with_interest(file, Interest::WRITABLE | Interest::ERROR) }?;
        Ok(Self(Some(channel)))
    }

    pub(super) async fn closed(&self) -> io::Result<()> {
        let Some(channel) = &self.0 else {
            return std::future::pending().await;
        };
        loop {
            let mut ready = channel.ready(Interest::WRITABLE | Interest::ERROR).await?;
            if ready.ready().is_error() || ready.ready().is_write_closed() {
                return Ok(());
            }
            ready.clear_ready();
        }
    }
}

pub(super) enum Outcome {
    Completed(anyhow::Result<Value>),
    Cancelled(ReleasedConnections),
    Closed(ReleasedConnections, Option<io::Error>),
}

enum End {
    Completed(anyhow::Result<Value>),
    Cancelled,
    Closed(Option<io::Error>),
}

pub(super) struct Requests<R> {
    reader: BufReader<R>,
    partial: Vec<u8>,
    pending: VecDeque<Vec<u8>>,
    input_closed: bool,
}

impl<R: AsyncRead + Unpin> Requests<R> {
    pub(super) fn new(reader: R) -> Self {
        Self {
            reader: BufReader::new(reader),
            partial: Vec::new(),
            pending: VecDeque::new(),
            input_closed: false,
        }
    }

    pub(super) async fn next(&mut self) -> io::Result<Option<Vec<u8>>> {
        if let Some(line) = self.pending.pop_front() {
            return Ok(Some(line));
        }
        if self.input_closed {
            return Ok(None);
        }
        let read = self.reader.read_until(b'\n', &mut self.partial).await?;
        if read == 0 {
            self.input_closed = true;
        }
        if self.partial.is_empty() {
            Ok(None)
        } else {
            Ok(Some(std::mem::take(&mut self.partial)))
        }
    }

    pub(super) async fn run<F, C>(
        &mut self,
        identity: &Value,
        owner: &ConnectionTasks,
        call: F,
        reply_closed: C,
    ) -> Outcome
    where
        F: Future<Output = anyhow::Result<Value>>,
        C: Future<Output = io::Result<()>>,
    {
        let end = {
            let call = owner.scope(call);
            tokio::pin!(call);
            tokio::pin!(reply_closed);
            loop {
                tokio::select! {
                    biased;
                    result = &mut call => break End::Completed(result),
                    closed = &mut reply_closed => break End::Closed(closed.err()),
                    read = self.reader.read_until(b'\n', &mut self.partial), if !self.input_closed => {
                        match read {
                            Ok(0) => {
                                self.input_closed = true;
                                if !self.partial.is_empty() {
                                    self.pending.push_back(std::mem::take(&mut self.partial));
                                }
                            }
                            Ok(_) => {
                                let line = std::mem::take(&mut self.partial);
                                match notification(&line, identity) {
                                    Some(Notification::Cancel) => break End::Cancelled,
                                    Some(Notification::Ignore) => continue,
                                    None => {},
                                }
                                if !line.iter().all(u8::is_ascii_whitespace) { self.pending.push_back(line); }
                            }
                            Err(error) => break End::Closed(Some(error)),
                        }
                    }
                }
            }
        }; // Drop the call and its owned embedding work before releasing DB tasks.
        match end {
            End::Completed(result) => Outcome::Completed(result),
            End::Cancelled => Outcome::Cancelled(owner.cancel_and_release().await),
            End::Closed(error) => Outcome::Closed(owner.cancel_and_release().await, error),
        }
    }
}

enum Notification {
    Cancel,
    Ignore,
}

fn notification(line: &[u8], identity: &Value) -> Option<Notification> {
    let Ok(RequestJson(request)) = serde_json::from_slice::<RequestJson>(line) else {
        return None;
    };
    if request["jsonrpc"] != "2.0"
        || request.get("id").is_some()
        || !request["method"]
            .as_str()
            .is_some_and(|method| method.starts_with("notifications/"))
    {
        return None;
    }
    let matches = request["method"] == "notifications/cancelled"
        && request["params"]["requestId"] == *identity
        && (identity.is_string() || identity.is_i64() || identity.is_u64())
        && request["params"].get("reason").is_none_or(Value::is_string);
    Some(if matches {
        Notification::Cancel
    } else {
        Notification::Ignore
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use tokio::io::AsyncWriteExt;

    fn cancels(line: &[u8], identity: &Value) -> bool {
        matches!(notification(line, identity), Some(Notification::Cancel))
    }

    #[tokio::test(start_paused = true)]
    async fn closed_input_drains_every_request_after_slow_work() {
        let (mut writer, reader) = tokio::io::duplex(256);
        writer.write_all(b"{\"jsonrpc\":\"2.0\",\"method\":\"notifications/cancelled\",\"params\":{\"requestId\":\"other\"}}\n").await.unwrap();
        writer.write_all(b"first\nsecond\nthird\n").await.unwrap();
        writer.shutdown().await.unwrap();
        let mut requests = Requests::new(reader);
        let owner = ConnectionTasks::default();
        let started = tokio::time::Instant::now();
        let outcome = requests
            .run(
                &json!("active"),
                &owner,
                async {
                    tokio::time::sleep(std::time::Duration::from_secs(60)).await;
                    Ok(json!("finished"))
                },
                std::future::pending(),
            )
            .await;
        assert!(matches!(outcome, Outcome::Completed(Ok(_))));
        assert!(tokio::time::Instant::now() - started >= std::time::Duration::from_secs(60));
        for expected in [b"first\n".as_slice(), b"second\n", b"third\n"] {
            assert_eq!(requests.next().await.unwrap().unwrap(), expected);
        }
        assert!(requests.next().await.unwrap().is_none());
    }

    #[tokio::test]
    async fn call_completion_keeps_a_partly_read_next_request() {
        let (mut writer, reader) = tokio::io::duplex(1);
        let (finish, finished) = tokio::sync::oneshot::channel();
        let task = tokio::spawn(async move {
            let mut requests = Requests::new(reader);
            let owner = ConnectionTasks::default();
            let outcome = requests
                .run(
                    &json!("active"),
                    &owner,
                    async {
                        finished.await.unwrap();
                        Ok(Value::Null)
                    },
                    std::future::pending(),
                )
                .await;
            assert!(matches!(outcome, Outcome::Completed(Ok(_))));
            requests
        });
        writer.write_all(b"{\"id\":").await.unwrap();
        finish.send(()).unwrap();
        let mut requests = task.await.unwrap();
        let send = tokio::spawn(async move {
            writer.write_all(b"\"next\"}\n").await.unwrap();
        });
        assert_eq!(
            requests.next().await.unwrap().unwrap(),
            b"{\"id\":\"next\"}\n"
        );
        send.await.unwrap();
    }

    #[tokio::test]
    async fn matching_cancellation_drops_work_before_returning() {
        struct Owned(std::sync::Arc<std::sync::atomic::AtomicBool>);
        impl Drop for Owned {
            fn drop(&mut self) {
                self.0.store(true, std::sync::atomic::Ordering::SeqCst);
            }
        }
        let stopped = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let owned = Owned(stopped.clone());
        let (mut writer, reader) = tokio::io::duplex(256);
        writer.write_all(b"{\"jsonrpc\":\"2.0\",\"method\":\"notifications/cancelled\",\"params\":{\"requestId\":\"active\"}}\nnext\n").await.unwrap();
        let mut requests = Requests::new(reader);
        let owner = ConnectionTasks::default();
        let outcome = requests
            .run(
                &json!("active"),
                &owner,
                async move {
                    let _owned = owned;
                    std::future::pending::<anyhow::Result<Value>>().await
                },
                std::future::pending(),
            )
            .await;
        assert!(matches!(outcome, Outcome::Cancelled(_)));
        assert!(stopped.load(std::sync::atomic::Ordering::SeqCst));
        assert_eq!(requests.next().await.unwrap().unwrap(), b"next\n");
    }

    #[tokio::test]
    async fn reply_pipe_loss_stops_work_even_if_input_is_open() {
        let (reader, writer) = std::io::pipe().unwrap();
        let channel =
            ReplyChannel::new(std::fs::File::from(std::os::fd::OwnedFd::from(writer))).unwrap();
        let (_sender, input) = tokio::io::duplex(128);
        let mut requests = Requests::new(input);
        let owner = ConnectionTasks::default();
        drop(reader);
        let outcome = requests
            .run(
                &json!("active"),
                &owner,
                std::future::pending(),
                channel.closed(),
            )
            .await;
        assert!(matches!(outcome, Outcome::Closed(_, None)));
    }

    #[tokio::test]
    async fn writable_reply_pipe_waits_until_the_reader_closes() {
        let (reader, writer) = std::io::pipe().unwrap();
        let channel =
            ReplyChannel::new(std::fs::File::from(std::os::fd::OwnedFd::from(writer))).unwrap();
        let watching = tokio::spawn(async move { channel.closed().await });
        tokio::task::yield_now().await;
        assert!(!watching.is_finished());
        drop(reader);
        watching.await.unwrap().unwrap();
    }

    #[test]
    fn cancellation_requires_the_same_valid_request_identity() {
        let notice = json!({"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":"active"}});
        assert!(cancels(
            &serde_json::to_vec(&notice).unwrap(),
            &json!("active")
        ));
        assert!(!cancels(
            &serde_json::to_vec(&notice).unwrap(),
            &json!("different")
        ));
        for invalid in [
            json!({"id":1,"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":"active"}}),
            json!({"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":"active","reason":false}}),
            json!({"jsonrpc":"2.0","method":"notifications/cancelled","params":{}}),
        ] {
            assert!(!cancels(
                &serde_json::to_vec(&invalid).unwrap(),
                &json!("active")
            ));
        }
        assert!(!cancels(br#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":"other","requestId":"active"}}"#, &json!("active")));
    }
}
