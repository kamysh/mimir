mod loader;
mod shared;
use anyhow::{Context, Result};
use std::future::Future;
use std::path::PathBuf;
use std::pin::Pin;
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
    fn query<'a>(&'a self, texts: &'a [String]) -> EmbedFuture<'a> {
        self.embed(texts)
    }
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

pub const HF_MODEL_ID: &str = "BAAI/bge-base-en-v1.5";
const MAX_SEQ_LEN: usize = 512;
pub const LOCAL_DIM: usize = 768;

type TractPlan = SimplePlan<TypedFact, Box<dyn TypedOp>, Graph<TypedFact, Box<dyn TypedOp>>>;

struct EmbedState {
    revision: shared::Revision,
    tokenizer: Tokenizer,
    model: TractPlan,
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

    // Only this attempt owns the partial file, including on read failure.
    struct Partial(PathBuf);
    impl Drop for Partial {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }
    let partial = Partial(dest.with_extension(format!("part-{}", uuid::Uuid::new_v4().simple())));
    let tmp = &partial.0;
    let mut file =
        std::fs::File::create(tmp).with_context(|| format!("creating {}", tmp.display()))?;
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

    std::fs::rename(tmp, dest).with_context(|| format!("renaming to {}", dest.display()))?;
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

    let revision = shared::revision(&root)?;
    let (mut tokenizer, model) = std::thread::scope(|scope| -> Result<_> {
        let tokenizer = scope.spawn(|| {
            Tokenizer::from_file(&tokenizer_path)
                .map_err(|e| anyhow::anyhow!("loading tokenizer: {e}"))
        });
        let model = loader::load(&model_path)
            .context("loading ONNX model")?
            .into_optimized()
            .context("optimizing ONNX model")?
            .into_runnable()
            .context("making model runnable")?;
        Ok((
            tokenizer
                .join()
                .map_err(|_| anyhow::anyhow!("tokenizer loader stopped"))??,
            model,
        ))
    })?;
    anyhow::ensure!(
        revision == shared::revision(&root)?,
        "encoder changed while loading"
    );
    tokenizer
        .with_truncation(None)
        .map_err(|error| anyhow::anyhow!("disabling tokenizer truncation: {error}"))?;
    tokenizer.with_padding(None);

    Ok(EmbedState {
        revision,
        tokenizer,
        model,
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
    if std::env::args_os().nth(1).as_deref() == Some(std::ffi::OsStr::new(shared::ARG)) {
        shared::serve().await?;
        return Ok(true);
    }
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
    let result = shared::run(request, false).await?;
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

impl LocalBackend {
    fn submit<'a>(&'a self, texts: &'a [String], interactive: bool) -> EmbedFuture<'a> {
        Box::pin(async move {
            if texts.is_empty() {
                return Ok(Vec::new());
            }
            let root = local_model_root(self.cache_dir.as_deref())?;
            let cache_dir = Some(std::path::absolute(root)?);
            shared::run(
                LocalRequest {
                    texts: texts.to_vec(),
                    batch_size: self.batch_size,
                    cache_dir,
                    download_key: uuid::Uuid::new_v4().simple().to_string(),
                },
                interactive,
            )
            .await
        })
    }
}

impl EmbeddingProvider for LocalBackend {
    fn embed<'a>(&'a self, texts: &'a [String]) -> EmbedFuture<'a> {
        self.submit(texts, false)
    }
    fn query<'a>(&'a self, texts: &'a [String]) -> EmbedFuture<'a> {
        self.submit(texts, true)
    }
}

// Bound the time between checkpoints without implementing a different
// Softmax. Only split the independent leading dimensions. Each tile starts
// on the original 64-byte alignment phase, even for odd-width rows.
fn row_tile(op: &tract_onnx::tract_core::ops::nn::Softmax, input: &TValue) -> Option<usize> {
    const COMPONENTS: usize = 65536;
    let width = *input.shape().last()?;
    if input.datum_type() != DatumType::F32
        || input.rank() < 2
        || op.axes.as_slice() != [input.rank() - 1]
        || width == 0
        || input.len() <= COMPONENTS
    {
        return None;
    }
    let rows = (COMPONENTS / width) / 16 * 16;
    (rows > 0).then_some(rows * width)
}

// Keep SimplePlan::run's evaluator and exact operation order. Each call
// owns separate wires, operator states and scratch space. Only the weights
// are shared with a query that runs while maintenance is suspended.
fn run_plan(
    plan: &TractPlan,
    inputs: TVec<TValue>,
    mut checkpoint: impl FnMut(),
) -> Result<TVec<TValue>> {
    SimpleState::new(plan)?.run_plan_with_eval(inputs, |session, op, node, inputs| {
        checkpoint();
        if let (None, Some(softmax), [input]) = (
            op.as_ref(),
            node.op_as::<tract_onnx::tract_core::ops::nn::Softmax>(),
            inputs.as_slice(),
        ) {
            if let Some(tile) = row_tile(softmax, input) {
                let mut output = inputs.into_iter().next().unwrap().into_tensor();
                let width = *output.shape().last().unwrap();
                let mut shape = vec![1; output.rank()];
                let outer = shape.len() - 2;
                shape[outer + 1] = width;
                for (i, group) in output.as_slice_mut::<f32>()?.chunks_mut(tile).enumerate() {
                    if i != 0 {
                        checkpoint();
                    }
                    shape[outer] = group.len() / width;
                    let batch = Tensor::from_shape(&shape, group)?;
                    let rows =
                        node.op()
                            .eval_with_session(node.id, session, tvec![batch.into()])?;
                    group.copy_from_slice(rows[0].as_slice::<f32>()?);
                }
                return Ok(tvec![output.into()]);
            }
        }
        tract_onnx::tract_core::plan::eval(session, op, node, inputs)
    })
}

fn embed_with_state(
    state: &EmbedState,
    texts: &[String],
    batch_size: Option<usize>,
    checkpoint: &mut dyn FnMut(&EmbedState),
) -> Result<Vec<Vec<f32>>> {
    // Single inputs carry exactly the two BGE boundary markers. Keep the
    // full tokenization, including the last partial window of each owner.
    let encoded = state
        .tokenizer
        .encode_batch(texts.to_vec(), true)
        .map_err(|e| anyhow::anyhow!("tokenizer encode_batch: {e}"))?;
    let mut windows = Vec::new();
    for (owner, enc) in encoded.iter().enumerate() {
        for ids in windows_for(enc.get_ids())? {
            windows.push((owner, ids));
        }
    }
    let mut result = vec![vec![0f32; LOCAL_DIM]; texts.len()];
    let mut counts = vec![0usize; texts.len()];
    let chunk_size = batch_size.unwrap_or(texts.len()).max(1);
    for chunk in windows.chunks(chunk_size) {
        let seq_len = chunk
            .iter()
            .map(|(_, ids)| ids.len())
            .max()
            .unwrap_or_default();
        // Keep the logical batch's original padding width. Bound the
        // suspended activations to one full window's worth of positions.
        for chunk in chunk.chunks(MAX_SEQ_LEN / seq_len) {
            let batch = chunk.len();
            let mut input_ids = vec![0i64; batch * seq_len];
            let mut attention_mask = vec![0i64; batch * seq_len];
            let token_type_ids = vec![0i64; batch * seq_len];
            for (b, (_, ids)) in chunk.iter().enumerate() {
                for (s, id) in ids.iter().enumerate() {
                    input_ids[b * seq_len + s] = i64::from(*id);
                    attention_mask[b * seq_len + s] = 1;
                }
            }

            let ids_t: Tensor =
                tract_ndarray::Array2::from_shape_vec((batch, seq_len), input_ids)?.into();
            let mask_t: Tensor =
                tract_ndarray::Array2::from_shape_vec((batch, seq_len), attention_mask)?.into();
            let types_t: Tensor =
                tract_ndarray::Array2::from_shape_vec((batch, seq_len), token_type_ids)?.into();

            let outputs = run_plan(
                &state.model,
                tvec![ids_t.into(), mask_t.into(), types_t.into()],
                || checkpoint(state),
            )
            .context("running ONNX model")?;

            // last_hidden_state: [batch, seq, 768]
            let hidden = outputs[0]
                .to_array_view::<f32>()
                .context("extracting model output")?;

            for (b, (owner, ids)) in chunk.iter().enumerate() {
                for s in 0..ids.len() {
                    for (d, sum) in result[*owner].iter_mut().enumerate() {
                        *sum += hidden[[b, s, d]];
                    }
                }
                counts[*owner] += ids.len();
            }
        }
    }
    for (embedding, count) in result.iter_mut().zip(counts) {
        anyhow::ensure!(count > 0, "Missing local embedding output");
        for value in embedding {
            *value /= count as f32;
        }
    }
    Ok(result)
}

fn windows_for(ids: &[u32]) -> Result<Vec<Vec<u32>>> {
    let [first, body @ .., last] = ids else {
        anyhow::bail!("BGE tokenizer omitted the sequence markers")
    };
    if ids.len() <= MAX_SEQ_LEN {
        return Ok(vec![ids.to_vec()]);
    }
    Ok(body
        .chunks(MAX_SEQ_LEN - 2)
        .map(|part| {
            let mut window = Vec::with_capacity(part.len() + 2);
            window.push(*first);
            window.extend_from_slice(part);
            window.push(*last);
            window
        })
        .collect())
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

#[cfg(test)]
#[test]
fn every_content_token_occurs_once_in_order() {
    for count in [0, 1, 509, 510, 511, 1020, 1160, 4096] {
        let ids: Vec<_> = (0..count + 2).collect();
        let windows = windows_for(&ids).unwrap();
        assert!(windows
            .iter()
            .all(|w| w.len() <= MAX_SEQ_LEN && w.first() == ids.first() && w.last() == ids.last()));
        let restored: Vec<_> = windows
            .iter()
            .flat_map(|w| w[1..w.len() - 1].iter().copied())
            .collect();
        assert_eq!(restored, ids[1..ids.len() - 1]);
    }
}

#[test]
fn query_between_operations_preserves_the_suspended_execution() -> Result<()> {
    use tract_onnx::tract_core::ops::identity::Identity;
    let mut graph = TypedModel::default();
    let source = graph.add_source("input", f32::fact([1]))?;
    let hidden = graph.wire_node("intermediate", Identity, &[source])?;
    let out = graph.wire_node("output", Identity, &hidden)?;
    graph.set_output_outlets(&out)?;
    let plan = graph.into_runnable()?;
    let mut turns = 0;
    let run = run_plan(&plan, tvec![tensor1(&[17f32]).into()], || {
        turns += 1;
        // Service a distinct query at every turn, including the boundary
        // between the two operations in a single model invocation.
        let result = plan.run(tvec![tensor1(&[turns as f32]).into()]).unwrap();
        assert_eq!(result[0].as_slice::<f32>().unwrap(), &[turns as f32]);
    })?;
    assert!(turns >= 2);
    assert_eq!(run[0].as_slice::<f32>()?, &[17f32]);
    Ok(())
}

#[test]
fn tiled_softmax_matches_uninterrupted_rows_and_keeps_the_tail() -> Result<()> {
    use tract_onnx::tract_core::ops::nn::Softmax;
    for width in [511, 512] {
        let mut graph = TypedModel::default();
        let source = graph.add_source("input", f32::fact([1, 2, 133, width]))?;
        let out = graph.wire_node(
            "normalize",
            Softmax {
                axes: tvec![3],
                ..Softmax::default()
            },
            &[source],
        )?;
        graph.set_output_outlets(&out)?;
        let plan = graph.into_runnable()?;
        let input = Tensor::from_shape(
            &[1, 2, 133, width],
            &(0..266 * width)
                .map(|n| (n % 179) as f32 / 31.0)
                .collect::<Vec<_>>(),
        )?;
        let expected = plan.run(tvec![input.clone().into()])?;
        let mut turns = 0;
        let actual = run_plan(&plan, tvec![input.into()], || turns += 1)?;
        assert!(turns >= 3);
        assert_eq!(actual[0].as_bytes(), expected[0].as_bytes());
    }
    Ok(())
}
