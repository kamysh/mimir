//! Controlled transport and PostgreSQL cancellation; no live model or account.
#[allow(dead_code)]
#[allow(clippy::duplicate_mod)]
#[path = "../../../tests/support/isolation.rs"]
mod isolation;

use super::{call_connected_tool, transport};
use mimir_core::{
    config::{Config, DatabaseConfig, SslMode},
    db,
};
use serde_json::{json, Value};
use tokio::io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader};

fn cancel(identity: &str) -> Vec<u8> {
    format!(
        "{}\n",
        json!({"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":identity}})
    )
    .into_bytes()
}

#[tokio::test(start_paused = true)]
async fn slow_connection_has_no_deadline_and_remains_cancellable() -> anyhow::Result<()> {
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
    let port = listener.local_addr()?.port();
    let config = Config {
        database: DatabaseConfig {
            host: "127.0.0.1".into(),
            port,
            dbname: "fixture".into(),
            user: "fixture".into(),
            password: None,
            pgpassfile: None,
            ssl_mode: SslMode::Disable,
            ssl_root_cert: None,
            ssl_client_cert: None,
            ssl_client_key: None,
        },
        embeddings: None,
        llm: None,
        judge: None,
        email: None,
        retirement: None,
    };
    let (accepted, ready) = tokio::sync::oneshot::channel();
    let server = tokio::spawn(async move {
        let (mut socket, _) = listener.accept().await.unwrap();
        accepted.send(()).unwrap();
        let mut bytes = Vec::new();
        socket.read_to_end(&mut bytes).await.unwrap();
        bytes
    });
    let (mut sender, input) = tokio::io::duplex(512);
    let running = tokio::spawn(async move {
        let mut requests = transport::Requests::new(input);
        let owner = db::ConnectionTasks::default();
        let mut service = None;
        requests
            .run(
                &json!("slow"),
                &owner,
                call_connected_tool(&mut service, &config, "list_beliefs", &json!({})),
                std::future::pending(),
            )
            .await
    });
    ready.await?;
    tokio::time::advance(std::time::Duration::from_secs(60)).await;
    assert!(!running.is_finished(), "a pending connection was expired");
    sender.write_all(&cancel("slow")).await?;
    assert!(matches!(running.await?, transport::Outcome::Cancelled(_)));
    assert!(!server.await?.is_empty());
    Ok(())
}

fn config() -> Config {
    Config {
        database: isolation::fixture().database_config(),
        embeddings: None,
        llm: None,
        judge: None,
        email: None,
        retirement: None,
    }
}

async fn retain_stderr(
    child: &mut tokio::process::Child,
    path: std::path::PathBuf,
) -> anyhow::Result<tokio::task::JoinHandle<std::io::Result<()>>> {
    let mut stderr = child.stderr.take().unwrap();
    let mut log = tokio::fs::File::create(&path).await?;
    eprintln!("Child stderr: {}", path.display());
    Ok(tokio::spawn(async move {
        tokio::io::copy(&mut stderr, &mut log).await?;
        log.flush().await
    }))
}

async fn wait_for_migration_lock(observer: &tokio_postgres::Client) -> anyhow::Result<()> {
    loop {
        if observer.query_one("SELECT EXISTS(SELECT 1 FROM pg_stat_activity WHERE datname=current_database() AND pid<>pg_backend_pid() AND state='active' AND wait_event_type='Lock' AND query LIKE '%pg_advisory_lock(671942184)%')", &[]).await?.get::<_, bool>(0) {
            return Ok(());
        }
        tokio::task::yield_now().await;
    }
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn input_eof_drains_all_accepted_process_requests() -> anyhow::Result<()> {
    let fixture = isolation::fixture();
    let observer = db::connect(&fixture.database_config()).await?;
    observer
        .batch_execute("SELECT pg_advisory_lock(671942184)")
        .await?;
    let mut child = tokio::process::Command::new(&fixture.mcp)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .kill_on_drop(true)
        .spawn()?;
    let stderr = retain_stderr(&mut child, fixture.root.join("eof-drain.stderr")).await?;
    let mut stdout = tokio::fs::File::create(fixture.root.join("eof-drain.stdout")).await?;
    let mut input = child.stdin.take().unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    for (identity, method, params) in [
        (
            "slow",
            "tools/call",
            json!({"name":"list_beliefs","arguments":{}}),
        ),
        ("queued-a", "tools/list", json!({})),
        ("queued-b", "tools/list", json!({})),
    ] {
        input
            .write_all(
                format!(
                    "{}\n",
                    json!({"jsonrpc":"2.0","id":identity,"method":method,"params":params})
                )
                .as_bytes(),
            )
            .await?;
    }
    input.shutdown().await?;
    drop(input);
    wait_for_migration_lock(&observer).await?;
    observer
        .batch_execute("SELECT pg_advisory_unlock(671942184)")
        .await?;
    for identity in ["slow", "queued-a", "queued-b"] {
        let mut line = String::new();
        assert_ne!(output.read_line(&mut line).await?, 0);
        stdout.write_all(line.as_bytes()).await?;
        let response = serde_json::from_str::<Value>(&line)?;
        assert_eq!(response["id"], identity);
        assert!(response["error"].is_null());
        if identity == "slow" {
            let body: Value =
                serde_json::from_str(response["result"]["content"][0]["text"].as_str().unwrap())?;
            assert_ne!(body["status"], "needs_correction");
            assert_ne!(body["status"], "needs_input");
        }
    }
    let mut remainder = Vec::new();
    output.read_to_end(&mut remainder).await?;
    stdout.write_all(&remainder).await?;
    stdout.flush().await?;
    assert!(remainder.is_empty());
    let status = child.wait().await?;
    tokio::fs::write(fixture.root.join("eof-drain.exit"), format!("{status}\n")).await?;
    stderr.await??;
    assert!(status.success());
    Ok(())
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn cancelling_startup_releases_migration_wait_and_keeps_transport_open() -> anyhow::Result<()>
{
    let fixture = isolation::fixture();
    let observer = db::connect(&fixture.database_config()).await?;
    observer
        .batch_execute("SELECT pg_advisory_lock(671942184)")
        .await?;
    let mut child = tokio::process::Command::new(&fixture.mcp)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .kill_on_drop(true)
        .spawn()?;
    let stderr = retain_stderr(&mut child, fixture.root.join("startup-cancel.stderr")).await?;
    let mut input = child.stdin.take().unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    input.write_all(format!("{}\n",json!({"jsonrpc":"2.0","id":"blocked","method":"tools/call","params":{"name":"list_beliefs","arguments":{}}})).as_bytes()).await?;
    wait_for_migration_lock(&observer).await?;
    input.write_all(&cancel("blocked")).await?;
    input
        .write_all(b"{\"jsonrpc\":\"2.0\",\"id\":\"after\",\"method\":\"tools/list\"}\n")
        .await?;
    let mut line = String::new();
    assert_ne!(output.read_line(&mut line).await?, 0);
    tokio::fs::write(fixture.root.join("startup-cancel.stdout"), &line).await?;
    assert_eq!(serde_json::from_str::<Value>(&line)?["id"], "after");
    // Cancellation sends no response for the cancelled request. The next
    // request can complete even while the migration lock remains held.
    input.shutdown().await?;
    drop(input);
    let status = child.wait().await?;
    tokio::fs::write(
        fixture.root.join("startup-cancel.exit"),
        format!("{status}\n"),
    )
    .await?;
    stderr.await??;
    assert!(status.success());
    observer
        .batch_execute("SELECT pg_advisory_unlock(671942184)")
        .await?;
    Ok(())
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn cancellation_rolls_back_private_writes_and_preserves_whole_commits() -> anyhow::Result<()>
{
    let config = config();
    let observer = db::connect(&config.database).await?;
    observer.batch_execute("CREATE TABLE mimir_test_cancel_cleanup (id uuid DEFAULT gen_random_uuid(), marker text NOT NULL)").await?;
    for committed in [false, true] {
        let database = config.database.clone();
        let marker = format!("cancel-{}", uuid::Uuid::new_v4().simple());
        let work_marker = marker.clone();
        let (prepared, ready) = tokio::sync::oneshot::channel();
        let (mut sender, input) = tokio::io::duplex(512);
        let running = tokio::spawn(async move {
            let mut requests = transport::Requests::new(input);
            let owner = db::ConnectionTasks::default();
            requests
                .run(
                    &json!("write"),
                    &owner,
                    async move {
                        let mut client = db::connect(&database).await?;
                        client
                            .execute(
                                "SELECT set_config('application_name',$1,false)",
                                &[&work_marker],
                            )
                            .await?;
                        let transaction = client.transaction().await?;
                        transaction
                            .execute(
                                "INSERT INTO mimir_test_cancel_cleanup(marker) VALUES($1)",
                                &[&work_marker],
                            )
                            .await?;
                        if committed {
                            transaction.commit().await?;
                            prepared.send(()).unwrap();
                            std::future::pending::<anyhow::Result<Value>>().await
                        } else {
                            prepared.send(()).unwrap();
                            let result = std::future::pending().await;
                            drop(transaction);
                            result
                        }
                    },
                    std::future::pending(),
                )
                .await
        });
        ready.await?;
        sender.write_all(&cancel("write")).await?;
        assert!(matches!(running.await?, transport::Outcome::Cancelled(_)));
        while observer
            .query_one(
                "SELECT EXISTS(SELECT 1 FROM pg_stat_activity WHERE application_name=$1)",
                &[&marker],
            )
            .await?
            .get::<_, bool>(0)
        {
            tokio::task::yield_now().await;
        }
        let rows: i64 = observer
            .query_one(
                "SELECT count(*) FROM mimir_test_cancel_cleanup WHERE marker=$1",
                &[&marker],
            )
            .await?
            .get(0);
        assert_eq!(rows, i64::from(committed));
    }
    observer
        .batch_execute("DROP TABLE mimir_test_cancel_cleanup")
        .await?;
    Ok(())
}
