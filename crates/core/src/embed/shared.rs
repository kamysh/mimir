//! One demand-started model per user. Two kernel FIFO queues provide
//! backpressure. Alternate when both are busy, starting with search.
use super::{
    embed_with_state, load_embed_state, local_model_root, EmbedState, LocalRequest, LocalWorker,
    HF_MODEL_ID, LOCAL_DIM,
};
use anyhow::{ensure, Context, Result};
use std::{
    fs::{self, File},
    os::unix::fs::{DirBuilderExt, MetadataExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::Duration,
};
use tokio::{
    io::{AsyncReadExt, AsyncWriteExt},
    net::{UnixListener, UnixStream},
    time::timeout,
};

pub(super) const ARG: &str = "--mimir-local-embedding-service";
const IDLE: Duration = Duration::from_secs(15);
type Reply = Result<Vec<Vec<f32>>, String>;

fn directory() -> Result<PathBuf> {
    let home = std::env::var_os("HOME").context("missing home directory")?;
    let base = std::env::var_os("XDG_RUNTIME_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(&home).join(".cache"));
    let dir = base.join("mimir-encoder-v1");
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&dir)?;
    let info = dir.symlink_metadata()?;
    ensure!(
        info.is_dir() && info.mode() & 0o077 == 0 && info.uid() == fs::metadata(home)?.uid(),
        "private encoder directory required"
    );
    Ok(dir)
}

fn start() -> Result<()> {
    #[cfg(target_os = "linux")]
    let exe = "/proc/self/exe";
    #[cfg(not(target_os = "linux"))]
    let exe = std::env::current_exe()?;
    let child = Command::new(exe)
        .arg(ARG)
        .env("MALLOC_MMAP_THRESHOLD_", "131072")
        .env("TOKIO_WORKER_THREADS", "2")
        .env("RAYON_NUM_THREADS", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .context("starting local encoder")?;
    // Reap even when the originating request is cancelled. Only the
    // service owns its idle timer, since other clients may still use it.
    let mut worker = LocalWorker {
        child,
        temporary: Vec::new(),
    };
    std::thread::Builder::new().spawn(move || {
        let _ = worker.child.wait();
    })?;
    Ok(())
}

async fn connect(path: &Path) -> Result<UnixStream> {
    if let Ok(stream) = UnixStream::connect(path).await {
        return Ok(stream);
    }
    start()?;
    for _ in 0..100 {
        tokio::time::sleep(Duration::from_millis(10)).await;
        if let Ok(stream) = UnixStream::connect(path).await {
            return Ok(stream);
        }
    }
    UnixStream::connect(path)
        .await
        .context("connecting to local encoder")
}

async fn exchange(path: &Path, payload: &[u8]) -> Result<Reply> {
    let mut socket = connect(path).await?;
    socket.write_all(payload).await?;
    socket.shutdown().await?;
    let mut buf = Vec::new();
    socket.read_to_end(&mut buf).await?;
    ensure!(!buf.is_empty(), "encoder closed connection before reply");
    Ok(serde_json::from_slice(&buf).unwrap_or_else(|e| Err(format!("invalid encoder reply: {e}"))))
}

pub(super) async fn run(request: LocalRequest, interactive: bool) -> Result<Vec<Vec<f32>>> {
    let path = directory()?.join(if interactive { "search" } else { "repair" });
    let bytes = serde_json::to_vec(&request)?;
    // A disappearing worker may race admission or die during inference.
    // Retry only transport failures. Provider errors are definitive.
    let response = match exchange(&path, &bytes).await {
        Ok(r) => r,
        Err(_) => exchange(&path, &bytes).await?,
    };
    let vectors = response.map_err(anyhow::Error::msg)?;
    ensure!(
        vectors.len() == request.texts.len()
            && vectors
                .iter()
                .all(|v| v.len() == LOCAL_DIM && v.iter().all(|x| x.is_finite())),
        "Local embedding worker returned an invalid vector count, dimension or component"
    );
    Ok(vectors)
}

#[derive(PartialEq)]
pub(super) struct Revision {
    root: PathBuf,
    files: [(u64, u64, i64, i64); 2],
}
pub(super) fn revision(root: &Path) -> Result<Revision> {
    let dir = root.join(HF_MODEL_ID.replace('/', "--"));
    let stamp = |name: &str| -> Result<_> {
        let meta = fs::metadata(dir.join(name))?;
        Ok((meta.dev(), meta.ino(), meta.ctime(), meta.ctime_nsec()))
    };
    Ok(Revision {
        root: root.to_owned(),
        files: [stamp("tokenizer.json")?, stamp("onnx/model.onnx")?],
    })
}

#[derive(Default)]
struct Slot(Option<EmbedState>);
impl Slot {
    fn encode(
        &mut self,
        req: LocalRequest,
        checkpoint: &mut dyn FnMut(&EmbedState),
    ) -> Result<Vec<Vec<f32>>> {
        ensure!(req.batch_size != Some(0), "invalid zero batch size");
        let root = local_model_root(req.cache_dir.as_deref())?;
        if self
            .0
            .as_ref()
            .is_none_or(|state| revision(&root).ok().as_ref() != Some(&state.revision))
        {
            self.0 = None;
            let state = load_embed_state(Some(&root))?;
            self.0 = Some(state);
        }
        let state = self.0.as_ref().context("missing encoder")?;
        Self::run_loaded(state, req, checkpoint)
    }

    fn run_loaded(
        state: &EmbedState,
        req: LocalRequest,
        checkpoint: &mut dyn FnMut(&EmbedState),
    ) -> Result<Vec<Vec<f32>>> {
        ensure!(req.batch_size != Some(0), "invalid zero batch size");
        let root = &state.revision.root;
        let result = embed_with_state(state, &req.texts, req.batch_size, checkpoint)?;
        ensure!(
            state.revision == revision(root)?,
            "local encoder changed during inference"
        );
        Ok(result)
    }
}

fn listen(path: &Path) -> Result<UnixListener> {
    match fs::remove_file(path) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
        _ => {}
    }
    Ok(UnixListener::bind(path)?)
}
pub(super) async fn serve() -> Result<()> {
    let dir = directory()?;
    let lock = File::create(dir.join("owner"))?;
    match lock.try_lock() {
        Ok(()) => {}
        Err(fs::TryLockError::WouldBlock) => return Ok(()),
        Err(e) => return Err(e.into()),
    }
    let search = listen(&dir.join("search"))?;
    let repair = listen(&dir.join("repair"))?;
    tract_linalg::multithread::set_default_executor(
        tract_linalg::multithread::Executor::multithread(4),
    );
    let mut slot = Slot::default();
    // Only fully read queries participate in a scheduling turn. A stalled
    // sender must not block the numerical work at a checkpoint.
    let (send, mut ready) = tokio::sync::mpsc::channel(1);
    let reader = tokio::spawn(async move {
        while let Ok((socket, _)) = search.accept().await {
            if let Some(call) = Call::read(socket).await {
                if send.send(call).await.is_err() {
                    break;
                }
            }
        }
    });
    let mut deferred = None;
    let mut prefer_repair = false;
    loop {
        let next = if let Some(call) = deferred.take().or_else(|| {
            if prefer_repair {
                None
            } else {
                ready.try_recv().ok()
            }
        }) {
            Some((call, true))
        } else {
            tokio::select! {biased;
                conn=repair.accept()=> {
                    let Some(call)=Call::read(conn?.0).await else {continue;};
                    Some((call,false))
                },
                call=ready.recv() => call.map(|c|(c,true)),
                _=tokio::time::sleep(IDLE)=>break,
            }
        };
        let Some((Call { socket, request }, interactive)) = next else {
            anyhow::bail!("encoder search listener stopped")
        };
        prefer_repair = interactive;
        let reply = tokio::task::block_in_place(|| {
            slot.encode(request, &mut |state| {
                if interactive || deferred.is_some() {
                    return;
                }
                let Ok(call) = ready.try_recv() else {
                    return;
                };
                // Never replace the model of a suspended execution. Keep
                // this FIFO head for the next top-level admission.
                let same = local_model_root(call.request.cache_dir.as_deref())
                    .and_then(|root| revision(&root))
                    .is_ok_and(|r| r == state.revision);
                if !same {
                    deferred = Some(call);
                    return;
                }
                let result = Slot::run_loaded(state, call.request, &mut |_| {});
                tokio::runtime::Handle::current().block_on(respond(call.socket, result));
            })
        });
        respond(socket, reply).await;
    }
    reader.abort();
    Ok(())
}

struct Call {
    socket: UnixStream,
    request: LocalRequest,
}

impl Call {
    async fn read(mut socket: UnixStream) -> Option<Self> {
        let mut bytes = Vec::new();
        timeout(IDLE, socket.read_to_end(&mut bytes))
            .await
            .ok()?
            .ok()?;
        let request = serde_json::from_slice(&bytes).ok()?;
        Some(Self { socket, request })
    }
}

async fn respond(mut socket: UnixStream, result: Result<Vec<Vec<f32>>>) {
    let reply: Reply = result.map_err(|e| format!("{e:#}"));
    if let Ok(encoded) = serde_json::to_vec(&reply) {
        let _ = timeout(IDLE, socket.write_all(&encoded)).await;
    }
}
