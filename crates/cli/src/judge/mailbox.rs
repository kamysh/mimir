//! Private endpoint registration and command receipts for judge coordination.

use super::config::RuntimeConfig;
use anyhow::{bail, ensure, Context, Result};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use std::{
    io,
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    sync::{Arc, OnceLock},
};
use tokio::{
    io::{AsyncBufReadExt, AsyncWriteExt, BufReader},
    net::{UnixListener, UnixStream},
};
use uuid::Uuid;

// Keep the address stable so upgrades still contend with older judge processes.
const SOCKET: &str = "mimir-judge-serve";

// Hold the kernel claim through Tokio shutdown and child cancellation.
static SERVER_ENDPOINT: OnceLock<Arc<UnixListener>> = OnceLock::new();

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Scope {
    state_dir: PathBuf,
    host: String,
    port: u16,
    database: String,
    user: String,
    project: Option<String>,
}

impl Scope {
    pub(super) fn new(settings: &RuntimeConfig, state_dir: &Path) -> Self {
        let db = &settings.core.database;
        Self {
            state_dir: state_dir.to_path_buf(),
            host: db.host.clone(),
            port: db.port,
            database: db.dbname.clone(),
            user: db.user.clone(),
            project: settings.judge.project.clone(),
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct Discussion {
    pub messages: Vec<(String, String)>,
    pub previous: Option<mimir_core::learning::Review>,
}

#[derive(Clone, Serialize, Deserialize)]
pub(super) struct Selection {
    pub held: super::state::DeferredReview,
    pub project: String,
    pub prior_review: i64,
}

#[derive(Serialize, Deserialize)]
pub(super) enum Command {
    InspectRepair {
        id: Uuid,
        revision: i64,
    },
    Prepare {
        selection: Box<Selection>,
        discussion: Option<Box<Discussion>>,
        #[serde(skip)]
        disconnect: Option<tokio::sync::watch::Receiver<bool>>,
    },
    Replace {
        selection: Box<Selection>,
        review: Box<mimir_core::learning::Review>,
    },
    Answer {
        #[serde(flatten)]
        selection: Box<Selection>,
        answer: String,
    },
}

#[derive(Serialize, Deserialize)]
pub(super) struct PreparedReview {
    pub expected_review: i64,
    pub review: mimir_core::learning::Review,
}

#[derive(Serialize, Deserialize)]
pub(super) enum Reply {
    Inspection {
        current: Option<Box<mimir_core::learning::ExperienceState>>,
        held: Option<Box<super::state::DeferredReview>>,
    },
    Report {
        code: i32,
        report: Box<super::state::Report>,
    },
    Prepared(Box<PreparedReview>),
    Question(String),
    Answered(Box<super::state::DeferredReview>),
    Repaired,
    Refused(String),
}

#[derive(Clone, Serialize, Deserialize)]
struct Greeting {
    incarnation: Uuid,
    scope: Scope,
}

#[derive(Deserialize)]
struct Request {
    incarnation: Uuid,
    scope: Scope,
    command: Command,
}

#[derive(Serialize)]
struct RequestRef<'a> {
    incarnation: Uuid,
    scope: &'a Scope,
    command: &'a Command,
}

pub(super) struct Owner {
    listener: Arc<UnixListener>,
    greeting: Greeting,
}

#[derive(Deserialize)]
struct FixtureEndpoint {
    root: PathBuf,
    token: String,
    database: String,
    user: String,
    mimir: PathBuf,
}

fn fixture_endpoint(settings: &RuntimeConfig) -> Result<Option<FixtureEndpoint>> {
    let Some(root) = std::env::var_os("MIMIR_TEST_ROOT").map(PathBuf::from) else {
        return Ok(None);
    };
    let metadata = std::fs::symlink_metadata(&root)?;
    ensure!(
        root.is_absolute()
            && metadata.is_dir()
            && metadata.uid() == effective_user()
            && metadata.mode() & 0o077 == 0,
        "invalid private judge test fixture directory"
    );
    let fixture: FixtureEndpoint =
        serde_json::from_slice(&std::fs::read(root.join("fixture.json"))?)?;
    let database = &settings.core.database;
    ensure!(
        fixture.root == root
            && fixture.mimir == root.join("target/debug/mimir")
            && std::env::current_exe()? == fixture.mimir
            && std::env::var("MIMIR_TEST_TOKEN").as_deref() == Ok(fixture.token.as_str())
            && fixture.token.len() >= 16
            && fixture.token.len() <= 64
            && fixture.token.bytes().all(|byte| byte.is_ascii_hexdigit())
            && settings.path.starts_with(&root)
            && database.host == "127.0.0.1"
            && database.dbname == fixture.database
            && database.user == fixture.user
            && database.dbname.starts_with("mimir_learning_test_")
            && database.user.starts_with("mimir_test_")
            && database
                .pgpassfile
                .as_ref()
                .is_some_and(|path| Path::new(path).starts_with(&root)),
        "judge test endpoint requires the disposable fixture binary and database"
    );
    Ok(Some(fixture))
}

fn address(settings: &RuntimeConfig) -> Result<PathBuf> {
    let fixture = fixture_endpoint(settings)?;
    #[cfg(target_os = "linux")]
    {
        use std::{ffi::OsString, os::unix::ffi::OsStringExt};
        let name = fixture.map_or_else(
            || SOCKET.to_owned(),
            |fixture| format!("{SOCKET}-test-{}", fixture.token),
        );
        let mut bytes = vec![0];
        bytes.extend_from_slice(name.as_bytes());
        Ok(OsString::from_vec(bytes).into())
    }
    #[cfg(not(target_os = "linux"))]
    {
        let directory = match fixture {
            Some(fixture) => fixture.root,
            None => std::fs::canonicalize("/tmp")?,
        };
        Ok(directory.join(format!("{SOCKET}.sock")))
    }
}

pub(super) async fn claim(settings: &RuntimeConfig, scope: Scope) -> Result<Owner> {
    let socket = address(settings)?;
    #[cfg(target_os = "linux")]
    let bound = UnixListener::bind(&socket);
    #[cfg(not(target_os = "linux"))]
    let bound = bind_pathname(&socket).await;
    let listener = bound.map_err(|error| {
        if error.kind() == io::ErrorKind::AddrInUse {
            anyhow::anyhow!("mimir judge watch is already running on this machine.")
        } else {
            anyhow::Error::new(error).context("register judge endpoint")
        }
    })?;
    let listener = Arc::new(listener);
    ensure!(
        SERVER_ENDPOINT.set(Arc::clone(&listener)).is_ok(),
        "mimir judge watch is already running in this process"
    );
    Ok(Owner {
        listener,
        greeting: Greeting {
            incarnation: Uuid::new_v4(),
            scope,
        },
    })
}

#[cfg(not(target_os = "linux"))]
async fn bind_pathname(socket: &Path) -> io::Result<UnixListener> {
    use std::os::unix::fs::FileTypeExt;
    let guard = socket.with_extension(format!("registration-{}", effective_user()));
    let _registration = super::state::State::lock(guard)
        .map_err(io::Error::other)?
        .ok_or_else(|| io::Error::from(io::ErrorKind::AddrInUse))?;
    match UnixListener::bind(socket) {
        Err(error) if error.kind() == io::ErrorKind::AddrInUse => {
            match UnixStream::connect(socket).await {
                Err(error) if error.kind() == io::ErrorKind::ConnectionRefused => {}
                _ => return Err(error),
            }
            let metadata = std::fs::symlink_metadata(socket)?;
            if !metadata.file_type().is_socket() || metadata.uid() != effective_user() {
                return Err(error);
            }
            std::fs::remove_file(socket)?;
            UnixListener::bind(socket)
        }
        bound => bound,
    }
}

pub(super) async fn connect(settings: &RuntimeConfig) -> Result<UnixStream> {
    let stream = UnixStream::connect(address(settings)?)
        .await
        .map_err(|error| match error.kind() {
            io::ErrorKind::NotFound | io::ErrorKind::ConnectionRefused => {
                anyhow::anyhow!("No judge watcher is running. Start `mimir judge watch`.")
            }
            _ => anyhow::Error::new(error).context("connect to the judge watcher"),
        })?;
    check_peer(&stream)?;
    Ok(stream)
}

impl Greeting {
    async fn receive(&self, stream: &mut UnixStream) -> Result<Command> {
        check_peer(stream)?;
        send(stream, self).await?;
        let request: Request = receive(stream).await?;
        ensure!(
            request.incarnation == self.incarnation,
            "judge owner changed before accepting the command"
        );
        ensure!(
            request.scope == self.scope,
            "judge command belongs to a different scope"
        );
        Ok(request.command)
    }
}

pub(super) async fn call(
    stream: &mut UnixStream,
    scope: &Scope,
    command: &Command,
) -> Result<Reply> {
    let greeting: Greeting =
        tokio::time::timeout(std::time::Duration::from_secs(10), receive(stream))
            .await
            .context("Watcher did not greet this client. No command was sent.")??;
    ensure!(
        &greeting.scope == scope,
        "judge watcher uses a different state directory, database, or project scope"
    );
    tokio::time::timeout(
        std::time::Duration::from_secs(10),
        send(
            stream,
            &RequestRef {
                incarnation: greeting.incarnation,
                scope,
                command,
            },
        ),
    )
    .await
    .context("Command transmission timed out. Check stored state before retrying.")??;
    let deadline = match command {
        Command::Prepare { .. } => 900,
        _ => 60,
    };
    tokio::time::timeout(std::time::Duration::from_secs(deadline), receive(stream))
        .await
        .context("Watcher response timed out. Check stored state before retrying.")?
        .context("Judge response is uncertain. Inspect the stored outcome before retrying.")
}

async fn reply(stream: &mut UnixStream, reply: &Reply) -> Result<()> {
    send(stream, reply).await
}

fn effective_user() -> u32 {
    unsafe { libc::geteuid() }
}

fn check_peer(stream: &UnixStream) -> Result<()> {
    ensure!(
        stream.peer_cred()?.uid() == effective_user(),
        "judge endpoint peer belongs to another user"
    );
    Ok(())
}

async fn send(stream: &mut UnixStream, value: &impl Serialize) -> Result<()> {
    let mut bytes = serde_json::to_vec(value)?;
    bytes.push(b'\n');
    stream.write_all(&bytes).await?;
    Ok(())
}

async fn receive<T: DeserializeOwned>(stream: &mut UnixStream) -> Result<T> {
    let mut bytes = Vec::new();
    let read = BufReader::new(stream).read_until(b'\n', &mut bytes).await?;
    if read == 0 {
        bail!("judge endpoint closed before replying");
    }
    ensure!(bytes.last() == Some(&b'\n'), "incomplete judge message");
    Ok(serde_json::from_slice(&bytes)?)
}

pub(super) struct RequestHandle {
    pub incarnation: Uuid,
    pub command: Command,
    pub respond: tokio::sync::oneshot::Sender<Reply>,
}

pub(super) struct Mailbox {
    pub requests: tokio::sync::mpsc::Receiver<RequestHandle>,
    greeting: tokio::sync::watch::Sender<Greeting>,
    accept: tokio::task::JoinHandle<()>,
}

impl Mailbox {
    pub(super) fn start(owner: Owner) -> Self {
        let (send, requests) = tokio::sync::mpsc::channel(16);
        let (greeting, current) = tokio::sync::watch::channel(owner.greeting);
        let acceptor = owner.listener;
        let accept = tokio::spawn(async move {
            let mut peers = tokio::task::JoinSet::new();
            let (done, _) = tokio::sync::watch::channel(false);
            loop {
                tokio::select! {
                    accepted = acceptor.accept(), if peers.len() < 32 => {
                        let mut stream = match accepted {
                            Ok((stream, _)) => stream,
                            Err(error) => {
                                eprintln!("Cannot accept a judge command: {error}");
                                tokio::select! {
                                    _ = tokio::time::sleep(std::time::Duration::from_millis(100)) => continue,
                                    _ = send.closed() => break,
                                }
                            }
                        };
                        let endpoint = current.borrow().clone();
                        let current = current.clone();
                        let send = send.clone();
                        let mut end = done.subscribe();
                        peers.spawn(async move {
                            let received = tokio::select! {
                                received = endpoint.receive(&mut stream) => received,
                                _ = end.changed() => return,
                            };
                            let Ok(mut command) = received else { return };
                            let (cancel, signal) = tokio::sync::watch::channel(false);
                            let preparing = if let Command::Prepare { disconnect, .. } = &mut command {
                                *disconnect = Some(signal);
                                true
                            } else { false };
                            let (respond, response) = tokio::sync::oneshot::channel();
                            let same_owner = current.borrow().incarnation == endpoint.incarnation;
                            let response = if !same_owner {
                                Reply::Refused("The judge watcher configuration changed. Reopen the command.".into())
                            } else if send.send(RequestHandle { incarnation: endpoint.incarnation, command, respond }).await.is_err() {
                                Reply::Refused("The judge watcher is shutting down.".into())
                            } else {
                                // Once admitted, a missing reply leaves the outcome uncertain.
                                let Ok(response) = (tokio::select! {
                                    result = response => result,
                                    _ = tokio::io::AsyncReadExt::read_u8(&mut stream), if preparing => {
                                        // One command per connection. Only a read-only
                                        // draft request can be cancelled by disconnect.
                                        let _ = cancel.send(true);
                                        return;
                                    }
                                }) else { return };
                                response
                            };
                            let _ = tokio::time::timeout(std::time::Duration::from_secs(5), reply(&mut stream, &response)).await;
                        });
                    }
                    _ = peers.join_next(), if !peers.is_empty() => {}
                    _ = send.closed() => break,
                }
            }
            drop(acceptor);
            let _ = done.send(true);
            while peers.join_next().await.is_some() {}
        });
        Self {
            requests,
            greeting,
            accept,
        }
    }

    pub(super) async fn shutdown(mut self) -> Result<()> {
        self.requests.close();
        while let Some(request) = self.requests.recv().await {
            let _ = request.respond.send(Reply::Refused(
                "The watcher is stopping. No operation started.".into(),
            ));
        }
        self.accept.await?;
        Ok(())
    }

    pub(super) fn incarnation(&self) -> Uuid {
        self.greeting.borrow().incarnation
    }

    pub(super) fn reconfigure(&self, scope: Scope) {
        self.greeting.send_replace(Greeting {
            incarnation: Uuid::new_v4(),
            scope,
        });
    }
}
