use serde::{Deserialize, Serialize};

// ── Embedding config ───────────────────────────────────────────────────────

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "lowercase")]
pub enum EmbeddingBackend {
    Voyage,
    #[serde(rename = "openai")]
    OpenAi,
    Local,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct EmbeddingsConfig {
    pub backend: EmbeddingBackend,
    /// Used by Voyage and OpenAI backends. Ignored for local.
    #[serde(default)]
    pub model: String,
    /// Required for Voyage and OpenAI. Not needed for local.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub api_key: Option<String>,
    /// Local backend: an optional positive batch size. Omission uses the whole input.
    pub batch_size: Option<std::num::NonZeroUsize>,
    /// Local backend: directory to cache downloaded model files.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cache_dir: Option<String>,
}

// ── SSL mode ───────────────────────────────────────────────────────────────

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Default)]
#[serde(rename_all = "kebab-case")]
pub enum SslMode {
    Disable,
    #[default]
    Prefer,
    Require,
    VerifyCa,
    VerifyFull,
}

// ── Retirement config ──────────────────────────────────────────────────────

/// User-owned retention policy for the defeated-belief sweep. The user
/// chooses `grace_hours` in configuration; absence never invents a deletion
/// policy, and no CLI/MCP call may override it.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct RetirementConfig {
    /// Hours since a belief was last defeated before it can be deleted.
    /// Must be a finite nonnegative number; zero explicitly requests
    /// immediate eligibility.
    pub grace_hours: f64,
}

impl RetirementConfig {
    fn validate(&self) -> anyhow::Result<()> {
        anyhow::ensure!(
            self.grace_hours.is_finite() && self.grace_hours >= 0.0,
            "[retirement].grace_hours must be a finite nonnegative number"
        );
        Ok(())
    }
}

// ── Database config ────────────────────────────────────────────────────────

#[derive(Clone, Serialize, Deserialize, PartialEq)]
pub struct DatabaseConfig {
    // ── Required ──────────────────────────────────────────────────────────
    pub host: String,
    pub port: u16,
    pub dbname: String,
    pub user: String,
    /// Literal password; precedes PGPASSWORD and password-file lookup.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub password: Option<String>,
    /// Password file; precedes PGPASSFILE and ~/.pgpass.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pgpassfile: Option<String>,

    // ── TLS (optional) ────────────────────────────────────────────────────
    /// SSL negotiation mode. Default: prefer.
    #[serde(default)]
    pub ssl_mode: SslMode,
    /// Path to PEM-encoded CA certificate for verify-ca / verify-full.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ssl_root_cert: Option<String>,
    /// Path to PEM-encoded client certificate (mutual TLS).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ssl_client_cert: Option<String>,
    /// Path to PEM-encoded client private key (mutual TLS).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ssl_client_key: Option<String>,
}

impl std::fmt::Debug for DatabaseConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DatabaseConfig")
            .field("host", &self.host)
            .field("port", &self.port)
            .field("dbname", &self.dbname)
            .field("user", &self.user)
            .field("password", &self.password.as_ref().map(|_| "[REDACTED]"))
            .field("pgpassfile", &self.pgpassfile)
            .field("ssl_mode", &self.ssl_mode)
            .finish_non_exhaustive()
    }
}

// ── Global config ──────────────────────────────────────────────────────────

#[derive(Clone, Serialize, Deserialize)]
pub struct Config {
    pub database: DatabaseConfig,
    /// Optional — required for load_document and query_document.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub embeddings: Option<EmbeddingsConfig>,
    /// Judge-owned sections, validated by `mimir judge` rather than the belief engine.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub llm: Option<toml::Table>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub judge: Option<toml::Table>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub email: Option<toml::Table>,
    /// User-owned retention policy for the defeated-belief sweep. Unset means
    /// sweeping is paused until the user chooses a grace period.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub retirement: Option<RetirementConfig>,
}

impl Config {
    pub(crate) fn validate(&self) -> anyhow::Result<()> {
        if let Some(retirement) = &self.retirement {
            retirement.validate()?;
        }
        Ok(())
    }
}

impl std::fmt::Debug for Config {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Config { contents: [REDACTED] }")
    }
}

fn write_private_config(path: &std::path::Path, content: &str) -> anyhow::Result<()> {
    use std::io::Write;
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(parent, std::fs::Permissions::from_mode(0o700))?;
        }
    }
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    options.open(path)?.write_all(content.as_bytes())?;
    Ok(())
}

impl Config {
    pub fn config_path() -> std::path::PathBuf {
        if let Some(path) = std::env::var_os("MIMIR_CONFIG") {
            return std::path::PathBuf::from(path);
        }
        let base = std::env::var("XDG_CONFIG_HOME")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|_| {
                let home = std::env::var("HOME").unwrap_or_default();
                std::path::PathBuf::from(home).join(".config")
            });
        base.join("mimir").join("config.toml")
    }

    pub fn load() -> anyhow::Result<Self> {
        let path = Self::config_path();
        if !path.exists() {
            anyhow::bail!(
                "no config file found at {}\n\
                 Run `mimir init` to create one.",
                path.display()
            );
        }
        Self::load_from_path(&path)
    }

    /// Load an explicitly selected file without changing process-global
    /// environment. The judge uses this before spawning any MCP child.
    pub fn load_from_path(path: &std::path::Path) -> anyhow::Result<Self> {
        Self::load_with_operations(path).map(|(config, _)| config)
    }

    pub fn load_with_operations(
        path: &std::path::Path,
    ) -> anyhow::Result<(Self, crate::operations::Operations)> {
        Self::decode_document(Self::read_document(path)?)
    }

    /// Preserve key presence for offline inspection. Never print the raw document.
    pub fn read_document(path: &std::path::Path) -> anyhow::Result<toml::Value> {
        let content = std::fs::read_to_string(path)
            .map_err(|_| anyhow::anyhow!("unable to read Mimir config at {}", path.display()))?;
        toml::from_str(&content).map_err(|_| {
            anyhow::anyhow!("invalid Mimir config TOML (source omitted to protect credentials)")
        })
    }

    pub fn decode_document(
        value: toml::Value,
    ) -> anyhow::Result<(Self, crate::operations::Operations)> {
        let operations = crate::operations::Operations::decode(&value)?;
        let config: Self = value
            .try_into()
            .map_err(|_| anyhow::anyhow!("invalid Mimir database/embedding configuration"))?;
        config.validate()?;
        Ok((config, operations))
    }

    /// Write a template config at the default path and return the path.
    /// Fails if the file already exists.
    pub fn create_template() -> anyhow::Result<std::path::PathBuf> {
        let path = Self::config_path();
        if path.exists() {
            anyhow::bail!("config already exists at {}", path.display());
        }
        let content = crate::operations::Operations::defaults()?.header()?
            + CONFIG_TEMPLATE
            + JUDGE_TEMPLATE
            + EMAIL_AND_RETENTION_TEMPLATE;
        write_private_config(&path, &content)?;
        Ok(path)
    }

    /// Build a config non-interactively from `KEY=VALUE` overrides on top of
    /// sane defaults (host=localhost, port=5432, dbname=mimir, user=mimir, no
    /// embeddings), write it to the default path, and return the path. Fails
    /// if the file already exists — same safety contract as `create_template`.
    ///
    /// Recognised keys: host, port, dbname, user, password, pgpassfile, ssl_mode, ssl_root_cert,
    /// ssl_client_cert, ssl_client_key, backend, model, api_key, batch_size,
    /// cache_dir. `backend`/`model`/`api_key`/`batch_size`/`cache_dir` populate
    /// `[embeddings]`, which is included only if `backend` is given.
    pub fn create_from_kv(pairs: &[(String, String)]) -> anyhow::Result<std::path::PathBuf> {
        let path = Self::config_path();
        if path.exists() {
            anyhow::bail!("config already exists at {}", path.display());
        }

        let mut database = DatabaseConfig {
            host: "localhost".to_string(),
            port: 5432,
            dbname: "mimir".to_string(),
            user: "mimir".to_string(),
            password: None,
            pgpassfile: None,
            ssl_mode: SslMode::default(),
            ssl_root_cert: None,
            ssl_client_cert: None,
            ssl_client_key: None,
        };
        let mut embeddings: Option<EmbeddingsConfig> = None;

        for (key, value) in pairs {
            match key.as_str() {
                "host" => database.host = value.clone(),
                "port" => {
                    database.port = value
                        .parse()
                        .map_err(|_| anyhow::anyhow!("invalid port: {value}"))?
                }
                "dbname" => database.dbname = value.clone(),
                "user" => database.user = value.clone(),
                "password" => database.password = Some(value.clone()),
                "pgpassfile" => database.pgpassfile = Some(value.clone()),
                "ssl_mode" => {
                    database.ssl_mode = match value.as_str() {
                        "disable" => SslMode::Disable,
                        "prefer" => SslMode::Prefer,
                        "require" => SslMode::Require,
                        "verify-ca" => SslMode::VerifyCa,
                        "verify-full" => SslMode::VerifyFull,
                        other => anyhow::bail!(
                            "invalid ssl_mode: {other} (expected disable/prefer/require/verify-ca/verify-full)"
                        ),
                    }
                }
                "ssl_root_cert" => database.ssl_root_cert = Some(value.clone()),
                "ssl_client_cert" => database.ssl_client_cert = Some(value.clone()),
                "ssl_client_key" => database.ssl_client_key = Some(value.clone()),
                "backend" => {
                    let backend = match value.as_str() {
                        "voyage" => EmbeddingBackend::Voyage,
                        "openai" => EmbeddingBackend::OpenAi,
                        "local" => EmbeddingBackend::Local,
                        other => {
                            anyhow::bail!("invalid backend: {other} (expected voyage/openai/local)")
                        }
                    };
                    let e = embeddings.get_or_insert_with(|| EmbeddingsConfig {
                        backend: EmbeddingBackend::Local,
                        model: String::new(),
                        api_key: None,
                        batch_size: None,
                        cache_dir: None,
                    });
                    e.backend = backend;
                }
                "model" => {
                    embeddings
                        .get_or_insert_with(|| EmbeddingsConfig {
                            backend: EmbeddingBackend::Local,
                            model: String::new(),
                            api_key: None,
                            batch_size: None,
                            cache_dir: None,
                        })
                        .model = value.clone();
                }
                "api_key" => {
                    embeddings
                        .get_or_insert_with(|| EmbeddingsConfig {
                            backend: EmbeddingBackend::Local,
                            model: String::new(),
                            api_key: None,
                            batch_size: None,
                            cache_dir: None,
                        })
                        .api_key = Some(value.clone());
                }
                "batch_size" => {
                    let batch_size = value
                        .parse()
                        .map_err(|_| anyhow::anyhow!("invalid batch_size: {value}"))?;
                    embeddings
                        .get_or_insert_with(|| EmbeddingsConfig {
                            backend: EmbeddingBackend::Local,
                            model: String::new(),
                            api_key: None,
                            batch_size: None,
                            cache_dir: None,
                        })
                        .batch_size = Some(batch_size);
                }
                "cache_dir" => {
                    embeddings
                        .get_or_insert_with(|| EmbeddingsConfig {
                            backend: EmbeddingBackend::Local,
                            model: String::new(),
                            api_key: None,
                            batch_size: None,
                            cache_dir: None,
                        })
                        .cache_dir = Some(value.clone());
                }
                other => anyhow::bail!("unrecognised config key: {other}"),
            }
        }

        let config = Config {
            database,
            embeddings,
            llm: None,
            judge: None,
            email: None,
            retirement: None,
        };
        let content = crate::operations::Operations::defaults()?.header()?
            + &toml::to_string_pretty(&config)?
            + JUDGE_TEMPLATE;

        write_private_config(&path, &content)?;
        Ok(path)
    }
}

const CONFIG_TEMPLATE: &str = r#"# ~/.config/mimir/config.toml — mimir global configuration
#
# Generated by `mimir init`. Edit and save to activate.

[database]

# ── Required ──────────────────────────────────────────────────────────────────
# PostgreSQL server address and application database.
# Password precedence: password below, nonempty PGPASSWORD, then password file.
# File selection: pgpassfile below, PGPASSFILE, then ~/.pgpass (chmod 600).

host   = "localhost"   # hostname or IP of the PostgreSQL server
port   = 5432          # PostgreSQL port
dbname = "mimir"       # name of the mimir database (must already exist)
user   = "mimir"       # PostgreSQL role used by mimir at runtime
# password = "literal password"   # Optional; TOML string escaping applies.
# pgpassfile = "/path/to/pgpass"   # Optional explicit password file.

# ── TLS (optional) ────────────────────────────────────────────────────────────
# Controls SSL/TLS negotiation between mimir and PostgreSQL.
#
# ssl_mode values:
#   disable     — never use TLS, even if the server offers it
#   prefer      — try TLS first, fall back to plain text (default)
#   require     — require TLS, but do not verify the server certificate
#   verify-ca   — require TLS and verify the server certificate is signed
#                 by a trusted CA (system trust or ssl_root_cert)
#   verify-full — like verify-ca, and also verify the server hostname
#                 matches the certificate CN/SAN (system trust or ssl_root_cert)
#
# ssl_mode      = "prefer"
# ssl_root_cert = "/path/to/ca.crt"      # CA certificate for verify-ca / verify-full
#
# Mutual TLS — present a client certificate to the server:
# ssl_client_cert = "/path/to/client.crt"
# ssl_client_key  = "/path/to/client.key"

# ── Embeddings (required for load_document / query_document) ──────────────────
# Without this section, the document RAG tools are disabled.
#
# Three backends are available:
#
#   local  — BGE-Base-EN-v1.5 (768 dims) via fastembed + ONNX Runtime.
#            No API key required. Model (~120 MB) is downloaded from HuggingFace
#            on first use and cached locally. Fully offline after that.
#
#   voyage — Voyage AI API (1024 dims for voyage-3-lite, etc.)
#            Requires api_key from voyageai.com. Never commit this file.
#
#   openai — OpenAI Embeddings API (1536 dims for text-embedding-3-small, etc.)
#            Requires api_key from platform.openai.com. Never commit this file.
#
# All load_document calls must use the same backend/model — mixing models
# produces incorrect similarity rankings and requires a full re-index to fix.
#
# [embeddings]
# backend = "local"
#
# --- or ---
#
# [embeddings]
# backend = "voyage"
# model   = "voyage-3-lite"
# api_key = "pa-..."
"#;

const JUDGE_TEMPLATE: &str = r#"
# Optional learning runtime. Configure both [judge] and [llm] to use it.
# See mimir judge --help and runtime/config.example.toml.
# [judge]
# workers = 4 # Concurrent reviews (format range 1 to 65535). Use 1 for sequential reviews.
# Warning: Each active review can use two PostgreSQL connections. Leave capacity
# for the watcher, other clients and spikes in demand. The safe worker count
# depends on your database settings and peak usage. Offline validation cannot
# verify available capacity.
# batch_size = 5  # Optional selection limit. Omit to select all pending reviews.
# mcp_command = "mimir-mcp"
#
# [llm]
# backend = "claude-code" # codex | command | api
# model = "YOUR_MODEL"
"#;

const EMAIL_AND_RETENTION_TEMPLATE: &str = r#"
# [email]
# enabled = false
#
# Retention policy for the defeated-belief sweep (sweep_expired_defeated). The
# USER chooses this; there is no per-call override and no default. While it is
# unset, sweeping refuses and deletes nothing.
#
# [retirement]
# grace_hours = 24
"#;

#[cfg(test)]
mod runtime_config_tests {
    use super::*;

    #[test]
    fn old_config_and_runtime_sections_round_trip_without_debug_secrets() {
        let base = "[database]\nhost='localhost'\nport=5432\ndbname='test'\nuser='test'\n";
        let old: Config = toml::from_str(base).unwrap();
        assert!(old.llm.is_none() && old.email.is_none() && old.judge.is_none());
        let text = format!("{base}\n[llm]\nbackend='api'\napi_key='secret-api'\n[email]\npassword='secret-email'\n[email.oauth]\nrefresh_token='secret-token'\n[judge]\nbatch_size=5\n");
        let cfg: Config = toml::from_str(&text).unwrap();
        assert!(!format!("{cfg:?}").contains("secret"));
        let saved = toml::to_string(&cfg).unwrap();
        let again: Config = toml::from_str(&saved).unwrap();
        assert_eq!(cfg.llm, again.llm);
        assert_eq!(cfg.email, again.email);
        assert_eq!(cfg.judge, again.judge);
    }

    #[test]
    fn retirement_grace_hours_is_validated_and_optional() {
        let base = "host='localhost'\nport=5432\ndbname='test'\nuser='test'\n";
        let absent: Config = toml::from_str(&format!("[database]\n{base}")).unwrap();
        assert!(
            absent.retirement.is_none(),
            "absence must not invent a policy"
        );
        let valid: Config =
            toml::from_str(&format!("[database]\n{base}[retirement]\ngrace_hours=24\n")).unwrap();
        assert_eq!(valid.retirement.unwrap().grace_hours, 24.0);
        for bad in ["-1", "nan", "inf"] {
            let text = format!("[database]\n{base}[retirement]\ngrace_hours={bad}\n");
            let parsed: Config = toml::from_str(&text).unwrap();
            assert!(
                parsed.validate().is_err(),
                "grace_hours={bad} must be rejected"
            );
        }
        let zero: Config =
            toml::from_str(&format!("[database]\n{base}[retirement]\ngrace_hours=0\n")).unwrap();
        assert!(zero.validate().is_ok(), "zero is an explicit choice");
    }

    #[test]
    #[cfg(unix)]
    fn config_creation_is_private_and_cannot_overwrite() {
        use std::os::unix::fs::PermissionsExt;
        let dir = std::env::temp_dir().join(format!("mimir-config-{}", uuid::Uuid::new_v4()));
        let path = dir.join("config.toml");
        write_private_config(&path, "secret").unwrap();
        assert_eq!(
            std::fs::metadata(&dir).unwrap().permissions().mode() & 0o777,
            0o700
        );
        assert_eq!(
            std::fs::metadata(&path).unwrap().permissions().mode() & 0o777,
            0o600
        );
        assert!(write_private_config(&path, "replacement").is_err());
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "secret");
        std::fs::remove_dir_all(dir).unwrap();
    }
}
