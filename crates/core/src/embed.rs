use anyhow::{Context, Result};
use std::future::Future;
use std::path::PathBuf;
use std::pin::Pin;
use std::sync::Mutex;
use tokenizers::Tokenizer;
use tract_onnx::prelude::*;

use crate::config::{EmbeddingBackend, EmbeddingsConfig};

// ---------------------------------------------------------------------------
// Trait
// ---------------------------------------------------------------------------

/// Boxed, sendable future returned by [`EmbeddingProvider::embed`].
pub type EmbedFuture<'a> = Pin<Box<dyn Future<Output = Result<Vec<Vec<f32>>>> + Send + 'a>>;

pub trait EmbeddingProvider: Send + Sync {
    fn embed<'a>(&'a self, texts: &'a [String]) -> EmbedFuture<'a>;
}

// ---------------------------------------------------------------------------
// Voyage AI
// ---------------------------------------------------------------------------

pub struct VoyageBackend {
    api_key: String,
    model: String,
    http: reqwest::Client,
}

impl VoyageBackend {
    fn new(api_key: String, model: String) -> Self {
        Self {
            api_key,
            model,
            http: reqwest::Client::new(),
        }
    }
}

impl EmbeddingProvider for VoyageBackend {
    fn embed<'a>(&'a self, texts: &'a [String]) -> EmbedFuture<'a> {
        Box::pin(async move {
            let body = serde_json::json!({
                "input": texts,
                "model": self.model,
                "input_type": "document"
            });
            let resp: serde_json::Value = self
                .http
                .post("https://api.voyageai.com/v1/embeddings")
                .bearer_auth(&self.api_key)
                .json(&body)
                .send()
                .await?
                .error_for_status()?
                .json()
                .await?;
            parse_embeddings(&resp, texts.len())
        })
    }
}

// ---------------------------------------------------------------------------
// OpenAI
// ---------------------------------------------------------------------------

pub struct OpenAiBackend {
    api_key: String,
    model: String,
    http: reqwest::Client,
}

impl OpenAiBackend {
    fn new(api_key: String, model: String) -> Self {
        Self {
            api_key,
            model,
            http: reqwest::Client::new(),
        }
    }
}

impl EmbeddingProvider for OpenAiBackend {
    fn embed<'a>(&'a self, texts: &'a [String]) -> EmbedFuture<'a> {
        Box::pin(async move {
            let body = serde_json::json!({
                "input": texts,
                "model": self.model
            });
            let resp: serde_json::Value = self
                .http
                .post("https://api.openai.com/v1/embeddings")
                .bearer_auth(&self.api_key)
                .json(&body)
                .send()
                .await?
                .error_for_status()?
                .json()
                .await?;
            parse_embeddings(&resp, texts.len())
        })
    }
}

// ---------------------------------------------------------------------------
// Local (tract ONNX + HuggingFace tokenizers)
// ---------------------------------------------------------------------------

const HF_MODEL_ID: &str = "BAAI/bge-base-en-v1.5";
const MAX_SEQ_LEN: usize = 512;
pub const LOCAL_DIM: usize = 768;

type TractPlan = SimplePlan<TypedFact, Box<dyn TypedOp>, Graph<TypedFact, Box<dyn TypedOp>>>;

struct EmbedState {
    tokenizer: Tokenizer,
    model: Mutex<TractPlan>,
}

pub struct LocalBackend {
    batch_size: Option<usize>,
    cache_dir: Option<PathBuf>,
}

impl LocalBackend {
    fn new(batch_size: Option<usize>, cache_dir: Option<String>) -> Self {
        let cache_dir = cache_dir.and_then(|p| {
            let t = p.trim().to_string();
            if t.is_empty() {
                None
            } else {
                Some(PathBuf::from(t))
            }
        });
        Self {
            batch_size,
            cache_dir,
        }
    }
}

/// Resolve the on-disk cache root for the model files. Uses the supplied
/// `cache_dir` if any, otherwise `$HOME/.cache/mimir/models`.
fn local_model_root(cache_dir: Option<&std::path::Path>) -> Result<std::path::PathBuf> {
    if let Some(p) = cache_dir {
        return Ok(p.to_path_buf());
    }
    let home = std::env::var_os("HOME")
        .ok_or_else(|| anyhow::anyhow!("HOME is not set; cannot locate cache directory"))?;
    Ok(std::path::PathBuf::from(home).join(".cache/mimir/models"))
}

/// Download `url` to `dest` if `dest` does not already exist. Writes to a
/// `.part` sibling first and renames on success so an interrupted download
/// never leaves a half-written file in place.
///
/// We use `reqwest::blocking` directly instead of `hf-hub` because hf-hub 0.3.2
/// has a redirect bug: when the CDN sends a relative `Location` header it
/// passes that string straight into `ureq::Agent::get()`, which fails with
/// `Bad URL: relative URL without a base`. `reqwest`'s redirect policy resolves
/// relative `Location` against the prior request's URL the way the HTTP spec
/// expects.
fn ensure_cached(url: &str, dest: &std::path::Path) -> Result<()> {
    if dest.exists() {
        return Ok(());
    }
    // `reqwest::blocking` builds (and on drop tears down) its own tokio runtime.
    // Model files are first fetched lazily from inside `tokio::spawn_blocking`
    // (embedder / reranker load on first query_relevant), and tearing a runtime
    // down inside any tokio context panics with "Cannot drop a runtime in a
    // context where blocking is not allowed". Run the whole blocking download on
    // a detached OS thread that carries no runtime context, so the teardown is
    // legal regardless of how we were called.
    let url = url.to_string();
    let dest = dest.to_path_buf();
    std::thread::spawn(move || download_blocking(&url, &dest))
        .join()
        .map_err(|_| anyhow::anyhow!("download thread panicked"))?
}

/// Blocking download of `url` to `dest`. Writes to a `.part` sibling first and
/// renames on success so an interrupted download never leaves a half-written
/// file in place. MUST run on a thread with no tokio runtime context (see
/// `ensure_cached`).
///
/// We use `reqwest::blocking` directly instead of `hf-hub` because hf-hub 0.3.2
/// has a redirect bug: when the CDN sends a relative `Location` header it passes
/// that string straight into `ureq::Agent::get()`, which fails with `Bad URL:
/// relative URL without a base`. `reqwest`'s redirect policy resolves relative
/// `Location` against the prior request's URL the way the HTTP spec expects.
fn download_blocking(url: &str, dest: &std::path::Path) -> Result<()> {
    use std::io::{Read, Write};

    if let Some(parent) = dest.parent() {
        std::fs::create_dir_all(parent)
            .with_context(|| format!("creating {}", parent.display()))?;
    }
    let name = dest
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| url.to_string());
    tracing::info!(url, dest = %dest.display(), "downloading model file");
    let client = reqwest::blocking::Client::builder()
        .timeout(None)
        .redirect(reqwest::redirect::Policy::custom(|attempt| {
            if attempt.previous().contains(attempt.url()) {
                attempt.error("Model download redirect cycle")
            } else {
                attempt.follow()
            }
        }))
        .build()
        .context("building HTTP client")?;
    let mut resp = client
        .get(url)
        .send()
        .with_context(|| format!("GET {url}"))?
        .error_for_status()
        .with_context(|| format!("HTTP error for {url}"))?;

    let total = resp.content_length();
    let bar = match total {
        Some(len) => indicatif::ProgressBar::new(len).with_style(
            indicatif::ProgressStyle::with_template(
                "mimir: downloading {msg} {bar:40.cyan/blue} {bytes}/{total_bytes} ({bytes_per_sec}, ETA {eta})",
            )
            .unwrap(),
        ),
        None => indicatif::ProgressBar::new_spinner().with_style(
            indicatif::ProgressStyle::with_template("mimir: downloading {msg} {bytes} ({bytes_per_sec})").unwrap(),
        ),
    };
    bar.set_message(name.clone());

    // Unique per-process suffix: two mimir-mcp processes cold-starting the same
    // model concurrently must not share one .part path, or their interleaved
    // writes race and the loser's fd ends up writing into an unlinked inode
    // after the winner's rename.
    let key = std::env::var("MIMIR_EMBEDDING_DOWNLOAD_KEY")
        .unwrap_or_else(|_| std::process::id().to_string());
    let tmp = dest.with_extension(format!("part-{key}"));
    let mut file =
        std::fs::File::create(&tmp).with_context(|| format!("creating {}", tmp.display()))?;
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = resp
            .read(&mut buf)
            .with_context(|| format!("reading body of {url}"))?;
        if n == 0 {
            break;
        }
        file.write_all(&buf[..n])
            .with_context(|| format!("writing {}", tmp.display()))?;
        bar.inc(n as u64);
    }
    bar.finish_with_message(format!("{name} ready"));

    std::fs::rename(&tmp, dest).with_context(|| format!("renaming to {}", dest.display()))?;
    Ok(())
}

fn load_embed_state(cache_dir: Option<&std::path::Path>) -> Result<EmbedState> {
    tracing::info!("initialising local embedding model ({HF_MODEL_ID}, {LOCAL_DIM} dims) — downloading on first use if not cached");

    // Cache layout: <root>/<model-id-with-/-replaced-by-->/{tokenizer.json, onnx/model.onnx}.
    let root = local_model_root(cache_dir)?;
    let model_dir = root.join(HF_MODEL_ID.replace('/', "--"));
    let tokenizer_path = model_dir.join("tokenizer.json");
    let model_path = model_dir.join("onnx/model.onnx");

    ensure_cached(
        &format!("https://huggingface.co/{HF_MODEL_ID}/resolve/main/tokenizer.json"),
        &tokenizer_path,
    )
    .context("downloading tokenizer.json")?;
    ensure_cached(
        &format!("https://huggingface.co/{HF_MODEL_ID}/resolve/main/onnx/model.onnx"),
        &model_path,
    )
    .context("downloading onnx/model.onnx")?;

    let mut tokenizer = Tokenizer::from_file(&tokenizer_path)
        .map_err(|e| anyhow::anyhow!("loading tokenizer: {e}"))?;
    tokenizer
        .with_truncation(None)
        .map_err(|error| anyhow::anyhow!("disabling tokenizer truncation: {error}"))?;

    let model = tract_onnx::onnx()
        .model_for_path(&model_path)
        .context("loading ONNX model")?
        .into_optimized()
        .context("optimizing ONNX model")?
        .into_runnable()
        .context("making model runnable")?;

    Ok(EmbedState {
        tokenizer,
        model: Mutex::new(model),
    })
}

#[derive(serde::Serialize, serde::Deserialize)]
struct LocalRequest {
    texts: Vec<String>,
    batch_size: Option<usize>,
    cache_dir: Option<PathBuf>,
    download_key: String,
}

/// The worker is private to the installed binaries. It does not load Mimir
/// configuration, connect to PostgreSQL or publish business records.
pub async fn local_worker_entrypoint() -> Result<bool> {
    use tokio::io::{AsyncReadExt, AsyncWriteExt};
    if std::env::args_os().nth(1).as_deref()
        != Some(std::ffi::OsStr::new("--mimir-local-embedding-worker"))
    {
        return Ok(false);
    }
    let mut bytes = Vec::new();
    tokio::io::stdin().read_to_end(&mut bytes).await?;
    let request: LocalRequest = serde_json::from_slice(&bytes)?;
    anyhow::ensure!(
        request.batch_size != Some(0),
        "batch_size must be positive when supplied; omit it to process all inputs"
    );
    anyhow::ensure!(
        !request.download_key.is_empty()
            && request
                .download_key
                .bytes()
                .all(|byte| byte.is_ascii_hexdigit()),
        "download_key must be a nonempty hexadecimal identifier"
    );
    std::env::set_var("MIMIR_EMBEDDING_DOWNLOAD_KEY", &request.download_key);
    let state = load_embed_state(request.cache_dir.as_deref())?;
    let result = embed_with_state(&state, &request.texts, request.batch_size)?;
    tokio::io::stdout()
        .write_all(&serde_json::to_vec(&result)?)
        .await?;
    Ok(true)
}

struct LocalWorker {
    child: std::process::Child,
    temporary: Vec<PathBuf>,
}

impl Drop for LocalWorker {
    fn drop(&mut self) {
        // std::process::Child remembers a reaped exit status. Its kill/wait
        // methods therefore cannot signal a reused PID after successful exit.
        let _ = self.child.kill();
        let _ = self.child.wait();
        for path in &self.temporary {
            let _ = std::fs::remove_file(path);
        }
    }
}

async fn run_local_worker(
    texts: &[String],
    batch_size: Option<usize>,
    cache_dir: Option<&std::path::Path>,
) -> Result<Vec<Vec<f32>>> {
    use tokio::io::{AsyncReadExt, AsyncWriteExt};
    let download_key = uuid::Uuid::new_v4().simple().to_string();
    let request = LocalRequest {
        texts: texts.to_vec(),
        batch_size,
        cache_dir: cache_dir.map(std::path::Path::to_path_buf),
        download_key: download_key.clone(),
    };
    let model_dir = local_model_root(cache_dir)?.join(HF_MODEL_ID.replace('/', "--"));
    // A running MCP session can outlive its installation. Execute the kernel's
    // link directly: resolving it first can yield a "(deleted)" pathname, and
    // the new file at the old location may speak a different worker protocol.
    #[cfg(target_os = "linux")]
    let executable = "/proc/self/exe";
    #[cfg(not(target_os = "linux"))]
    let executable = std::env::current_exe()?;
    let child = std::process::Command::new(executable)
        .arg("--mimir-local-embedding-worker")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .context("starting owned local embedding worker")?;
    let mut worker = LocalWorker {
        child,
        temporary: vec![
            model_dir
                .join("tokenizer.json")
                .with_extension(format!("part-{download_key}")),
            model_dir
                .join("onnx/model.onnx")
                .with_extension(format!("part-{download_key}")),
        ],
    };
    let mut input = tokio::fs::File::from_std(std::fs::File::from(std::os::fd::OwnedFd::from(
        worker
            .child
            .stdin
            .take()
            .context("embedding worker stdin missing")?,
    )));
    let mut output = tokio::fs::File::from_std(std::fs::File::from(std::os::fd::OwnedFd::from(
        worker
            .child
            .stdout
            .take()
            .context("embedding worker stdout missing")?,
    )));
    let mut errors = tokio::fs::File::from_std(std::fs::File::from(std::os::fd::OwnedFd::from(
        worker
            .child
            .stderr
            .take()
            .context("embedding worker stderr missing")?,
    )));
    let encoded = serde_json::to_vec(&request)?;
    let mut response = Vec::new();
    let mut stderr = Vec::new();
    tokio::try_join!(
        async move {
            input.write_all(&encoded).await?;
            input.flush().await?;
            drop(input);
            Ok::<_, std::io::Error>(())
        },
        output.read_to_end(&mut response),
        errors.read_to_end(&mut stderr)
    )?;
    let status = worker.child.wait()?;
    anyhow::ensure!(
        status.success(),
        "Local embedding worker failed: {status}: {}",
        String::from_utf8_lossy(&stderr)
    );
    let vectors: Vec<Vec<f32>> =
        serde_json::from_slice(&response).context("invalid local embedding worker result")?;
    anyhow::ensure!(
        vectors.len() == texts.len()
            && vectors.iter().all(|vector| vector.len() == LOCAL_DIM
                && vector.iter().all(|component| component.is_finite())),
        "Local embedding worker returned an invalid vector count, dimension or component"
    );
    Ok(vectors)
}

impl EmbeddingProvider for LocalBackend {
    fn embed<'a>(&'a self, texts: &'a [String]) -> EmbedFuture<'a> {
        let texts = texts.to_vec();
        let batch_size = self.batch_size;
        Box::pin(async move {
            if texts.is_empty() {
                return Ok(vec![]);
            }
            run_local_worker(&texts, batch_size, self.cache_dir.as_deref()).await
        })
    }
}

fn embed_with_state(
    state: &EmbedState,
    texts: &[String],
    batch_size: Option<usize>,
) -> Result<Vec<Vec<f32>>> {
    let chunk_size = batch_size.unwrap_or(texts.len()).max(1);
    let mut all_embeddings = Vec::with_capacity(texts.len());

    for chunk in texts.chunks(chunk_size) {
        let mut encodings = state
            .tokenizer
            .encode_batch(chunk.to_vec(), true)
            .map_err(|e| anyhow::anyhow!("tokenizer encode_batch: {e}"))?;

        // This is the model's approved physical capacity, not a Mimir quota.
        // Validate the complete input, never silently discard tokens.
        let seq_len = encodings
            .iter()
            .map(|e| e.get_ids().len())
            .max()
            .unwrap_or(0);
        anyhow::ensure!(seq_len <= MAX_SEQ_LEN,
            "Local BGE input has {seq_len} tokens; this model supports {MAX_SEQ_LEN} positions. No input was truncated. Ask the user to select a capable backend or approve changing the content.");
        let batch = chunk.len();

        let mut input_ids = vec![0i64; batch * seq_len];
        let mut attention_mask = vec![0i64; batch * seq_len];
        let mut token_type_ids = vec![0i64; batch * seq_len];

        for (b, enc) in encodings.iter_mut().enumerate() {
            let ids = enc.get_ids();
            let masks = enc.get_attention_mask();
            let types = enc.get_type_ids();
            let len = ids.len().min(seq_len);
            for s in 0..len {
                input_ids[b * seq_len + s] = ids[s] as i64;
                attention_mask[b * seq_len + s] = masks[s] as i64;
                token_type_ids[b * seq_len + s] = types[s] as i64;
            }
        }

        let ids_t: Tensor =
            tract_ndarray::Array2::from_shape_vec((batch, seq_len), input_ids)?.into();
        let mask_t: Tensor =
            tract_ndarray::Array2::from_shape_vec((batch, seq_len), attention_mask.clone())?.into();
        let types_t: Tensor =
            tract_ndarray::Array2::from_shape_vec((batch, seq_len), token_type_ids)?.into();

        let outputs = state
            .model
            .lock()
            .map_err(|_| anyhow::anyhow!("model mutex poisoned"))?
            .run(tvec![ids_t.into(), mask_t.into(), types_t.into()])
            .context("running ONNX model")?;

        // last_hidden_state: [batch, seq, 768]
        let hidden = outputs[0]
            .to_array_view::<f32>()
            .context("extracting model output")?;

        for b in 0..batch {
            let mut emb = vec![0f32; LOCAL_DIM];
            let mut count = 0f32;
            for s in 0..seq_len {
                if attention_mask[b * seq_len + s] > 0 {
                    for d in 0..LOCAL_DIM {
                        emb[d] += hidden[[b, s, d]];
                    }
                    count += 1.0;
                }
            }
            if count > 0.0 {
                for v in &mut emb {
                    *v /= count;
                }
            }
            all_embeddings.push(emb);
        }
    }
    Ok(all_embeddings)
}

// ---------------------------------------------------------------------------
// Factory
// ---------------------------------------------------------------------------

pub fn make_backend(cfg: &EmbeddingsConfig) -> Box<dyn EmbeddingProvider> {
    match cfg.backend {
        EmbeddingBackend::Voyage => Box::new(VoyageBackend::new(
            cfg.api_key.clone().unwrap_or_default(),
            cfg.model.clone(),
        )),
        EmbeddingBackend::OpenAi => Box::new(OpenAiBackend::new(
            cfg.api_key.clone().unwrap_or_default(),
            cfg.model.clone(),
        )),
        EmbeddingBackend::Local => Box::new(LocalBackend::new(
            cfg.batch_size.map(std::num::NonZeroUsize::get),
            cfg.cache_dir.clone(),
        )),
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn parse_embeddings(resp: &serde_json::Value, count: usize) -> Result<Vec<Vec<f32>>> {
    let data = resp["data"]
        .as_array()
        .ok_or_else(|| anyhow::anyhow!("missing 'data' array in embedding response"))?;
    anyhow::ensure!(
        data.len() == count,
        "embedding response count does not match input"
    );
    let mut vectors = vec![None; count];
    let mut dimension = None;
    for item in data {
        let index = item["index"]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or_else(|| anyhow::anyhow!("invalid embedding response index"))?;
        anyhow::ensure!(index < count, "embedding response index is outside input");
        anyhow::ensure!(
            vectors[index].is_none(),
            "duplicate embedding response index"
        );
        let values = item["embedding"]
            .as_array()
            .ok_or_else(|| anyhow::anyhow!("missing 'embedding' in data item"))?;
        match dimension {
            None => dimension = Some(values.len()),
            Some(expected) => anyhow::ensure!(
                values.len() == expected,
                "inconsistent embedding dimensions"
            ),
        }
        vectors[index] = Some(
            values
                .iter()
                .map(|value| {
                    value
                        .as_f64()
                        .map(|number| number as f32)
                        .ok_or_else(|| anyhow::anyhow!("non-numeric value in embedding"))
                })
                .collect::<Result<Vec<_>>>()?,
        );
    }
    vectors
        .into_iter()
        .map(|vector| vector.ok_or_else(|| anyhow::anyhow!("missing embedding response index")))
        .collect()
}

#[cfg(test)]
mod response_tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn dropping_worker_stops_reaps_and_removes_partial_download() {
        use std::io::{BufRead, BufReader};
        let path = std::env::temp_dir().join(format!("mimir-worker-{}.part", uuid::Uuid::new_v4()));
        std::fs::write(&path, b"unfinished download").unwrap();
        let mut child = std::process::Command::new("sh")
            .args(["-c", "printf 'ready\\n'; read line"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        let pid = child.id();
        let mut line = String::new();
        BufReader::new(child.stdout.take().unwrap())
            .read_line(&mut line)
            .unwrap();
        assert_eq!(line, "ready\n");
        let worker = LocalWorker {
            child,
            temporary: vec![path.clone()],
        };
        drop(worker);
        assert!(!path.exists());
        #[cfg(target_os = "linux")]
        assert!(
            !std::path::Path::new(&format!("/proc/{pid}")).exists(),
            "worker must be reaped before cancellation returns"
        );
    }

    #[test]
    fn provider_order_does_not_change_input_association() {
        let response =
            json!({"data":[{"index":1,"embedding":[3.0,4.0]}, {"index":0,"embedding":[1.0,2.0]}]});
        assert_eq!(
            parse_embeddings(&response, 2).unwrap(),
            vec![vec![1.0, 2.0], vec![3.0, 4.0]]
        );
        assert!(parse_embeddings(&json!({"data":[]}), 0).unwrap().is_empty());
    }

    #[test]
    fn malformed_associations_are_rejected_without_truncation() {
        for data in [
            json!([]),
            json!([{"index":0,"embedding":[1.0]}]),
            json!([{"index":0,"embedding":[1.0]},{"index":0,"embedding":[2.0]}]),
            json!([{"index":0,"embedding":[1.0]},{"index":2,"embedding":[2.0]}]),
            json!([{"index":0,"embedding":[1.0]},{"index":1,"embedding":[2.0,3.0]}]),
            json!([{"index":0,"embedding":[1.0]},{"embedding":[2.0]}]),
            json!([{"index":0,"embedding":[1.0]},{"index":-1,"embedding":[2.0]}]),
            json!([{"index":0,"embedding":[1.0]},{"index":1,"embedding":["invalid"]}]),
        ] {
            assert!(parse_embeddings(&json!({"data":data}), 2).is_err());
        }
    }
}
