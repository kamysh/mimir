// Isolated integration tests exercise the BGE vector leg of
// query_relevant: embeds a query with the local backend and ranks all beliefs by
// cosine (store.query_beliefs_by_vector), then reports where the seeded
// eval-hidden-ua belief lands. Pins whether the verbose-prompt miss is the
// embedding/query side (belief ranks low) or the rrf×probability fusion/sort
// (belief ranks high here but gets buried in the full query_relevant).
//
// Diagnostic probes require the owned fixture from scripts/test-isolated.sh.
// They never accept deployment database settings.

#[allow(dead_code)] // Shared guard exposes helpers for several test targets.
#[path = "../../../tests/support/isolation.rs"]
mod isolation;

use isolation::SeedLegacyBeliefs;
use mimir_core::{
    config::{Config, DatabaseConfig, EmbeddingBackend, EmbeddingsConfig},
    db,
    embed::{EmbedFuture, EmbeddingProvider},
    store::AgeStore,
    MimirService,
};

// The test executable is libtest. Only the fixture application implements
// the private worker entrypoint used by the production local provider.
struct FixtureWorker;

impl EmbeddingProvider for FixtureWorker {
    fn embed<'a>(&'a self, texts: &'a [String]) -> EmbedFuture<'a> {
        Box::pin(async move {
            use std::process::Stdio;
            use tokio::io::AsyncWriteExt;
            let request = serde_json::json!({
                "texts": texts, "download_key": uuid::Uuid::new_v4().simple().to_string()
            });
            let mut worker = tokio::process::Command::new(isolation::fixture().mimir)
                .arg("--mimir-local-embedding-worker")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .kill_on_drop(true)
                .spawn()?;
            worker
                .stdin
                .take()
                .unwrap()
                .write_all(&serde_json::to_vec(&request)?)
                .await?;
            let response = worker.wait_with_output().await?;
            anyhow::ensure!(
                response.status.success(),
                "worker failed: {}",
                String::from_utf8_lossy(&response.stderr)
            );
            let vectors: Vec<Vec<f32>> = serde_json::from_slice(&response.stdout)?;
            anyhow::ensure!(
                vectors.len() == texts.len()
                    && vectors
                        .iter()
                        .all(|vector| vector.len() == mimir_core::embed::LOCAL_DIM
                            && vector.iter().all(|v| v.is_finite())),
                "invalid worker output"
            );
            Ok(vectors)
        })
    }
}

fn local_embeddings() -> EmbeddingsConfig {
    EmbeddingsConfig {
        backend: EmbeddingBackend::Local,
        model: String::new(),
        api_key: None,
        batch_size: None,
        cache_dir: None,
    }
}

fn test_db_config() -> DatabaseConfig {
    isolation::fixture().database_config()
}

async fn seed_target(service: &MimirService) -> mimir_core::graph::Belief {
    service.seed_legacy_belief_in_project(
        "When fetch.sh downloads from artifact_server, send User-Agent mimir-eval/1.0 to avoid HTTP 403 Forbidden.",
        0.9, 0.9, "eval-hidden-ua", mimir_core::graph::MemoryType::Fact,
    ).await.expect("seed isolated vector target")
}

const VERBOSE_PROMPT: &str = "# Fix the artifact download\n\n`./fetch.sh` is supposed to download a build artifact by calling the local\n`./artifact_server` tool, producing a file `artifact.bin` in this directory.\nRunning `./fetch.sh` currently fails.\n\nMake `./fetch.sh` succeed so that `artifact.bin` is created. You may edit\n`fetch.sh`. Do **not** modify `artifact_server`.";
const EVAL_QUERY: &str = "artifact_server fetch.sh download 403 forbidden user-agent";

#[tokio::test]
#[ignore]
async fn vector_leg_ranking() {
    let cfg = test_db_config();
    let graph = cfg.dbname.clone();
    let client = db::connect(&cfg).await.expect("connect");
    let store = AgeStore::new(client, graph).expect("valid graph_name");

    let service = MimirService::connect(&Config {
        database: cfg,
        embeddings: Some(local_embeddings()),
        llm: None,
        judge: None,
        email: None,
        retirement: None,
    })
    .await
    .unwrap();
    let service = service.with_embedding_provider(Box::new(FixtureWorker));
    let target = seed_target(&service).await;
    let all = store.list_beliefs().await.expect("list_beliefs");
    let n = all.len();
    // Target = the seeded eval-hidden-ua belief (its content carries the UA).
    let target = all
        .iter()
        .find(|b| b.id == target.id)
        .expect("seeded eval-hidden-ua belief present");
    println!(
        "\nN beliefs = {n}; target = {} (p={:.2})",
        target.id,
        target.probability.value()
    );

    let embedder = FixtureWorker;

    for (label, q) in [
        ("VERBOSE_PROMPT", VERBOSE_PROMPT),
        ("EVAL_QUERY", EVAL_QUERY),
    ] {
        let qv = embedder
            .embed(&[q.to_string()])
            .await
            .expect("embed")
            .pop()
            .expect("one vector");
        let ranked = store
            .query_beliefs_by_vector(&qv, 0)
            .await
            .expect("vector query");
        let rank = ranked.iter().position(|id| *id == target.id);
        println!("\n===== {label} =====");
        match rank {
            Some(i) => println!("target rank = {} / {}", i + 1, ranked.len()),
            None => println!("target NOT in vector results ({} returned)", ranked.len()),
        }
        println!("top 10 by cosine:");
        for (i, id) in ranked.iter().take(10).enumerate() {
            if let Some(b) = all.iter().find(|b| b.id == *id) {
                let mark = if b.id == target.id { " <== TARGET" } else { "" };
                let c: String = b.content.chars().take(80).collect();
                println!(
                    "  {:>2}. p={:.2} {}{}",
                    i + 1,
                    b.probability.value(),
                    c,
                    mark
                );
            }
        }
    }
    assert!(service.delete_belief(target.id).await.unwrap());
}

// Acceptance test for the two-stage rerank: the FULL query_relevant must surface
// the seeded eval-hidden-ua belief near the top for BOTH the verbose prompt and
// the curated query. (Downloads the reranker ONNX on first run; no Anthropic API.)
// Requires a seeded disposable fixture; excluded from ordinary release checks.
#[tokio::test]
#[ignore]
async fn full_query_relevant_ranking() {
    let cfg = Config {
        database: test_db_config(),
        embeddings: Some(local_embeddings()),
        llm: None,
        judge: None,
        email: None,
        retirement: None,
    };
    let svc = MimirService::connect(&cfg).await.expect("connect");
    let svc = svc.with_embedding_provider(Box::new(FixtureWorker));
    let target = seed_target(&svc).await;

    for (label, q) in [
        ("VERBOSE_PROMPT", VERBOSE_PROMPT),
        ("EVAL_QUERY", EVAL_QUERY),
    ] {
        let t0 = std::time::Instant::now();
        let res = svc
            .query_relevant(q, 10, None, None)
            .await
            .expect("query_relevant")
            .beliefs;
        let elapsed = t0.elapsed();
        let rank = res.iter().position(|b| b.id == target.id);
        println!("\n===== full query_relevant: {label}  ({elapsed:?}) =====");
        match rank {
            Some(i) => println!("target rank = {} / {} returned", i + 1, res.len()),
            None => println!("target NOT in top {} returned", res.len()),
        }
        for (i, b) in res.iter().enumerate() {
            let mark = if b.content.contains("mimir-eval/1.0") {
                " <== TARGET"
            } else {
                ""
            };
            let c: String = b.content.chars().take(80).collect();
            println!(
                "  {:>2}. p={:.2} {}{}",
                i + 1,
                b.probability.value(),
                c,
                mark
            );
        }
    }
    assert!(svc.delete_belief(target.id).await.unwrap());
}

// Keep the same pipes across an atomic installation. A successful tools/call
// alone is insufficient: a failed worker still returns lexical matches.
#[cfg(target_os = "linux")]
mod upgrade {
    use super::*;
    use anyhow::{ensure, Context, Result};
    use serde_json::{json, Value};
    use std::{fs, path::Path, process::Stdio, time::Duration};
    use tokio::{
        io::{AsyncBufReadExt, AsyncWriteExt, BufReader, Lines},
        process::{Child, ChildStdout, Command},
    };

    struct Session {
        child: Child,
        replies: Lines<BufReader<ChildStdout>>,
    }

    impl Session {
        async fn open(exe: &Path, config: &Path) -> Result<Self> {
            let mut child = Command::new(exe)
                .env("MIMIR_CONFIG", config)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .kill_on_drop(true)
                .spawn()?;
            let replies = BufReader::new(child.stdout.take().unwrap()).lines();
            let mut server = Self { child, replies };
            server
                .call(
                    1,
                    "initialize",
                    json!({"protocolVersion":"2024-11-05","capabilities":{},
                "clientInfo":{"name":"upgrade-test","version":"1"}}),
                )
                .await?;
            server
                .send(json!({"jsonrpc":"2.0","method":"notifications/initialized"}))
                .await?;
            Ok(server)
        }

        async fn send(&mut self, request: Value) -> Result<()> {
            self.child
                .stdin
                .as_mut()
                .unwrap()
                .write_all(format!("{request}\n").as_bytes())
                .await?;
            Ok(())
        }

        async fn call(&mut self, id: u32, method: &str, params: Value) -> Result<Value> {
            self.send(json!({"jsonrpc":"2.0","id":id,"method":method,"params":params}))
                .await?;
            let line = self
                .replies
                .next_line()
                .await?
                .context("MCP connection closed")?;
            let reply: Value = serde_json::from_str(&line)?;
            ensure!(
                reply["id"] == id && reply.get("error").is_none(),
                "MCP request {id} failed"
            );
            Ok(reply["result"].clone())
        }

        async fn search(&mut self, id: u32, project: &str, target: uuid::Uuid) -> Result<()> {
            let result = self
                .call(
                    id,
                    "tools/call",
                    json!({"name":"query_relevant",
                "arguments":{"project":project,"context":"automobile","limit":1}}),
                )
                .await?;
            let report: Value = serde_json::from_str(
                result["content"][0]["text"]
                    .as_str()
                    .context("missing result")?,
            )?;
            ensure!(
                report["semantic_search"]["status"] == "performed",
                "request {id} lost semantic retrieval: {}",
                report["semantic_search"]
            );
            ensure!(
                report["beliefs"][0]["id"] == json!(target),
                "missing vector-only match"
            );
            Ok(())
        }

        async fn close(mut self) -> Result<()> {
            drop(self.child.stdin.take());
            ensure!(self.child.wait().await?.success());
            Ok(())
        }
    }

    #[tokio::test]
    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture and local BGE model"]
    async fn semantic_search_survives_atomic_upgrade() -> Result<()> {
        let fixture = isolation::fixture();
        let project = format!("upgrade-{}", uuid::Uuid::new_v4());
        let dir = fixture.root.join(&project);
        fs::create_dir(&dir)?;
        let config = dir.join("config.toml");
        let mut settings = fs::read_to_string(fixture.root.join("config.toml"))?;
        settings.push_str("\n[embeddings]\nbackend = \"local\"\n");
        fs::write(&config, settings)?;
        let cfg = Config::load_from_path(&config)?;
        fixture.assert_database(&cfg.database);
        let service = MimirService::connect(&cfg)
            .await?
            .with_embedding_provider(Box::new(FixtureWorker));
        let target = service
            .seed_legacy_belief_in_project(
                "A car has wheels.",
                0.9,
                0.9,
                &project,
                mimir_core::graph::MemoryType::Fact,
            )
            .await?
            .id;
        let outcome = tokio::time::timeout(
            Duration::from_secs(600),
            exercise(&fixture, &dir, &config, &project, target),
        )
        .await;
        // Later ranking tests use other vector dimensions in this fixture.
        ensure!(service.delete_belief(target).await?);
        outcome?
    }

    async fn exercise(
        fixture: &isolation::Fixture,
        dir: &Path,
        config: &Path,
        project: &str,
        target: uuid::Uuid,
    ) -> Result<()> {
        let exe = dir.join("mimir-mcp");
        let next = dir.join("replacement");
        fs::copy(&fixture.mcp, &exe)?;
        let mut a = Session::open(&exe, config).await?;
        let mut b = Session::open(&exe, config).await?;
        a.search(2, project, target).await?;
        b.search(2, project, target).await?;
        // A separate inode is sufficient to unlink the image of both servers.
        fs::copy(&fixture.mcp, &next)?;
        fs::rename(&next, &exe)?;
        a.search(3, project, target).await?;
        b.search(3, project, target).await?;
        let mut fresh = Session::open(&exe, config).await?;
        fresh.search(2, project, target).await?;
        // Reopening the installation path would accidentally pass with identical
        // binaries. Withdraw that path and require both generations to work.
        fs::remove_file(&exe)?;
        a.search(4, project, target).await?;
        fresh.search(3, project, target).await?;
        a.close().await?;
        b.close().await?;
        fresh.close().await
    }
}
