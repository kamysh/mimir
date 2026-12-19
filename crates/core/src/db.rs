use anyhow::Result;
use include_dir::{include_dir, Dir};
use std::{
    future::Future,
    sync::{Arc, Mutex},
};
use tokio_postgres::Client;

use crate::config::{DatabaseConfig, SslMode};

const SEARCH_PATH: &str = "public,ag_catalog";

static MIGRATIONS_DIR: Dir<'static> = include_dir!("$CARGO_MANIFEST_DIR/migrations");
const RECEIPT_JSON: &str = include_str!("../migrations/.kryzhen-import-receipt.json");

fn embedded_migrations() -> anyhow::Result<Vec<kryzhen::Migration>> {
    let mut files: Vec<_> = MIGRATIONS_DIR
        .files()
        .filter(|f| f.path().extension().and_then(|e| e.to_str()) == Some("sql"))
        .collect();
    files.sort_by_key(|f| f.path());
    let mut all = Vec::new();
    for f in files {
        let label = f.path().to_string_lossy();
        let text = f
            .contents_utf8()
            .ok_or_else(|| anyhow::anyhow!("migration file is not valid UTF-8: {}", label))?;
        let blocks = kryzhen::parser::parse_file(text, &label)?;
        all.extend(kryzhen::file::apply_implicit_deps(blocks));
    }
    Ok(all)
}

/// Run kryzhen migrations against the database. Called once at startup.
///
/// Migrations and the sqlx import receipt are embedded at compile time.
/// If `_sqlx_migrations` exists (pre-v0.10 mimir DB), imports the sqlx history
/// into `mallard.applied_migrations` first — idempotent if already done or absent.
pub async fn migrate(cfg: &DatabaseConfig) -> Result<()> {
    let migrations = embedded_migrations()?;
    let mut client = connect(cfg).await?;
    // Parallel MCP connections can start with the same new embedded migration.
    // Serialize schema changes across processes, not just within one client.
    client
        .query("SELECT pg_advisory_lock(671942184)", &[])
        .await?;
    let receipt: kryzhen::sqlx_import::Receipt = serde_json::from_str(RECEIPT_JSON)?;
    let result: Result<()> = async {
        kryzhen::sqlx_import::import(&mut client, &receipt, &migrations)
            .await
            .map_err(anyhow::Error::from)?;
        apply_migrations(&mut client, &migrations).await?;
        Ok(())
    }
    .await;
    let unlocked = client
        .query("SELECT pg_advisory_unlock(671942184)", &[])
        .await;
    result?;
    unlocked?;
    Ok(())
}

/// Kryzhen 2's template executor restricts search_path to the target schema.
/// Mimir's immutable historical SQL also resolves AGE operators in ag_catalog.
/// Keep Kryzhen's validation and ledger, but execute the original SQL with the
/// application's search path. The body and both ledger rows commit atomically.
async fn apply_migrations(client: &mut Client, migrations: &[kryzhen::Migration]) -> Result<()> {
    kryzhen::validation::check_duplicate_names(migrations)?;
    let ordered = kryzhen::graph::topo_sort(migrations.to_vec())?;
    kryzhen::postgres::ensure_schema(client).await?;
    let checksums = kryzhen::postgres::load_applied(client).await?;
    let applied = kryzhen::postgres::load_applied_for_schema(client, "public").await?;
    kryzhen::validation::check_checksums(&ordered, &checksums)?;
    for migration in &ordered {
        if applied.contains(&migration.name) {
            continue;
        }
        let mut tx = client.transaction().await?;
        tx.batch_execute(&format!("SET LOCAL search_path TO {SEARCH_PATH}"))
            .await?;
        tx.batch_execute(&migration.script).await?;
        kryzhen::postgres::record_applied(&mut tx, migration, "public").await?;
        tx.commit().await?;
    }
    Ok(())
}

fn connection_config(cfg: &DatabaseConfig) -> tokio_postgres::Config {
    let mut pg_cfg = tokio_postgres::Config::new();
    pg_cfg.host(&cfg.host);
    pg_cfg.port(cfg.port);
    pg_cfg.dbname(&cfg.dbname);
    pg_cfg.user(&cfg.user);
    pg_cfg.options(format!("-c search_path={SEARCH_PATH}"));
    if let Some(pw) = crate::password::resolve(
        cfg.password.as_deref(),
        cfg.pgpassfile.as_deref(),
        &cfg.host,
        cfg.port,
        &cfg.dbname,
        &cfg.user,
    ) {
        pg_cfg.password(pw);
    }

    pg_cfg.ssl_mode(match cfg.ssl_mode {
        SslMode::Disable => tokio_postgres::config::SslMode::Disable,
        SslMode::Prefer => tokio_postgres::config::SslMode::Prefer,
        SslMode::Require | SslMode::VerifyCa | SslMode::VerifyFull => {
            tokio_postgres::config::SslMode::Require
        }
    });

    pg_cfg
}

/// Open a single tokio-postgres connection.
///
/// tokio-postgres handles SslMode::Prefer natively: it sends an SSLRequest and
/// falls back to plaintext if the server declines TLS. This requires passing
/// the TLS connector directly to `cfg.connect()` — deadpool commits the
/// connector type before the SSLRequest exchange, breaking Prefer fallback.
async fn open(
    cfg: &DatabaseConfig,
) -> Result<(
    Client,
    tokio_postgres::Connection<
        tokio_postgres::Socket,
        postgres_native_tls::TlsStream<tokio_postgres::Socket>,
    >,
)> {
    let tls = crate::tls::connector(
        &cfg.ssl_mode,
        cfg.ssl_root_cert.as_deref(),
        cfg.ssl_client_cert.as_deref(),
        cfg.ssl_client_key.as_deref(),
    )?;
    Ok(connection_config(cfg).connect(tls).await?)
}

pub async fn connect(cfg: &DatabaseConfig) -> Result<Client> {
    use futures_util::future::Either;
    // Only an explicitly plaintext connection without certificate options
    // can omit building a TLS context. All other combinations go through
    // connector(), including invalid combinations that it must reject.
    let (client, conn) = if cfg.ssl_mode == SslMode::Disable
        && cfg.ssl_root_cert.is_none()
        && cfg.ssl_client_cert.is_none()
        && cfg.ssl_client_key.is_none()
    {
        let (client, conn) = connection_config(cfg)
            .connect(tokio_postgres::NoTls)
            .await?;
        (client, Either::Left(conn))
    } else {
        let (client, conn) = open(cfg).await?;
        (client, Either::Right(conn))
    };
    let task = tokio::spawn(async move {
        if let Err(e) = conn.await {
            tracing::error!("postgres connection error: {e}");
        }
    });
    // MCP owns every connection opened by its active request, including
    // migration connections. Other callers keep the existing connection API.
    let mut task = Some(task);
    let _ = CONNECTION_OWNER.try_with(|owner| {
        let mut owned = owner.lock().unwrap_or_else(|error| error.into_inner());
        owned.retain(|driver| !driver.task.is_finished());
        owned.push(OwnedConnection {
            task: task.take().expect("connection registered once"),
            cancellation: client.cancel_token(),
            config: cfg.clone(),
        });
    });
    Ok(client)
}

struct OwnedConnection {
    task: tokio::task::JoinHandle<()>,
    cancellation: tokio_postgres::CancelToken,
    config: DatabaseConfig,
}

impl Drop for OwnedConnection {
    fn drop(&mut self) {
        self.task.abort();
    }
}

tokio::task_local! {
    static CONNECTION_OWNER: Arc<Mutex<Vec<OwnedConnection>>>;
}

/// Session-local ownership; no saved execution state or database checkpoint.
#[derive(Default)]
pub struct ConnectionTasks {
    owned: Arc<Mutex<Vec<OwnedConnection>>>,
}

/// Constructible only after every registered connection task has stopped.
pub struct ReleasedConnections {
    _released: (),
}

impl ConnectionTasks {
    pub async fn scope<F: Future>(&self, future: F) -> F::Output {
        CONNECTION_OWNER.scope(self.owned.clone(), future).await
    }

    pub async fn cancel_and_release(&self) -> ReleasedConnections {
        self.stop(true).await
    }

    pub async fn release(&self) -> ReleasedConnections {
        self.stop(false).await
    }

    async fn stop(&self, cancel_running: bool) -> ReleasedConnections {
        let tasks =
            std::mem::take(&mut *self.owned.lock().unwrap_or_else(|error| error.into_inner()));
        for mut driver in tasks {
            if cancel_running && !driver.task.is_finished() {
                // Cancel the server statement as well as closing its local
                // driver. A failed cancellation still discards the connection;
                // it is never reused with unfinished rollback queued on it.
                let cancellation = async {
                    let tls = crate::tls::connector(
                        &driver.config.ssl_mode,
                        driver.config.ssl_root_cert.as_deref(),
                        driver.config.ssl_client_cert.as_deref(),
                        driver.config.ssl_client_key.as_deref(),
                    )?;
                    driver.cancellation.cancel_query(tls).await?;
                    Ok::<_, anyhow::Error>(())
                }
                .await;
                if let Err(error) = cancellation {
                    tracing::warn!(%error, "Could not send database cancellation; discarding the owned connection");
                }
            }
            driver.task.abort();
            if let Err(error) = (&mut driver.task).await {
                if !error.is_cancelled() {
                    tracing::warn!(%error, "Owned database task ended during cleanup");
                }
            }
        }
        ReleasedConnections { _released: () }
    }
}

impl Drop for ConnectionTasks {
    fn drop(&mut self) {
        for driver in self
            .owned
            .lock()
            .unwrap_or_else(|error| error.into_inner())
            .iter()
        {
            driver.task.abort();
        }
    }
}

/// Own a database subscription before checking pending reviews. PostgreSQL
/// queues notifications received during a batch; no polling timer is needed.
pub struct WorkSubscription {
    _client: Client,
    events: tokio::sync::mpsc::UnboundedReceiver<Result<()>>,
    connection: tokio::task::JoinHandle<()>,
}

impl WorkSubscription {
    pub async fn subscribe(cfg: &DatabaseConfig) -> Result<Self> {
        let (client, mut connection) = open(cfg).await?;
        let (send, events) = tokio::sync::mpsc::unbounded_channel();
        let task = tokio::spawn(async move {
            while let Some(message) = std::future::poll_fn(|cx| connection.poll_message(cx)).await {
                let event = match message {
                    Ok(tokio_postgres::AsyncMessage::Notification(_)) => Ok(()),
                    Ok(_) => continue,
                    Err(error) => Err(error.into()),
                };
                let failed = event.is_err();
                if send.send(event).is_err() || failed {
                    break;
                }
            }
        });
        let subscription = Self {
            _client: client,
            events,
            connection: task,
        };
        subscription
            ._client
            .batch_execute("LISTEN mimir_review_work")
            .await?;
        Ok(subscription)
    }

    pub async fn changed(&mut self) -> Result<()> {
        self.events
            .recv()
            .await
            .ok_or_else(|| anyhow::anyhow!("The database work listener disconnected."))?
    }
}

impl Drop for WorkSubscription {
    fn drop(&mut self) {
        self.connection.abort();
    }
}
