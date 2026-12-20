//! Offline inspection. Only named scalar fields may be displayed.
//! Keep the catalogue in sync with Mimir.ConfigurationReport.
use super::Checked;
use crate::judge::config::Backend;
use mimir_core::config::{EmbeddingBackend, SslMode};
use mimir_notifications::config::{Auth, OAuthProvider};
use toml::Value;

#[derive(Clone, Copy)]
enum Applies {
    Always,
    Passfile,
    Tls,
    Embedding,
    Hosted,
    Local,
    Judging,
    CodexOnly,
    ApiOnly,
    CommandOnly,
    Mail,
    Authenticated,
    PasswordAuth,
    Oauth,
    Microsoft,
}
#[derive(Clone, Copy)]
enum Fallback {
    Mandatory,
    LookupPassword,
    LookupFile,
    PreferTls,
    SystemRoots,
    Unset,
    Disabled,
    ModelChoice,
    EmptyKey,
    WholeInput,
    ModelCache,
    NoSweep,
    WorkerLimit,
    AllPending,
    AllProjects,
    McpProgram,
    NoArgs,
    CliEffort,
    ProviderUrl,
    MailSwitch,
    NoRecipients,
    NoDaily,
    MailTimeout,
    MailRetry,
    MailAttempts,
}
#[derive(Clone, Copy)]
enum Disclosure {
    Public,
    Hidden,
}

struct Setting {
    key: &'static str,
    applies: Applies,
    fallback: Fallback,
    disclosure: Disclosure,
    meaning: &'static str,
}
use Applies::*;
use Disclosure::*;
use Fallback::*;

const fn setting(
    key: &'static str,
    applies: Applies,
    fallback: Fallback,
    disclosure: Disclosure,
    meaning: &'static str,
) -> Setting {
    Setting {
        key,
        applies,
        fallback,
        disclosure,
        meaning,
    }
}

#[rustfmt::skip]
const CATALOGUE:&[Setting] = &[
    setting("config_version", Always, Mandatory, Public, "Configuration format understood by this binary."),
    setting("logging.directory", Always, Mandatory, Public, "Directory for append-only operational logs."),
    setting("database.host", Always, Mandatory, Public, "PostgreSQL server address or Unix socket directory."),
    setting("database.port", Always, Mandatory, Public, "PostgreSQL connection port."),
    setting("database.dbname", Always, Mandatory, Public, "Database containing the belief graph."),
    setting("database.user", Always, Mandatory, Public, "PostgreSQL login role."),
    setting("database.password", Always, LookupPassword, Hidden, "Literal password takes precedence over PGPASSWORD and password files."),
    setting("database.pgpassfile", Passfile, LookupFile, Hidden, "File searched for a matching database password."),
    setting("database.ssl_mode", Always, PreferTls, Public, "TLS policy. Prefer tries TLS and permits plaintext fallback. Verify-full checks server identity."),
    setting("database.ssl_root_cert", Tls, SystemRoots, Hidden, "Extra trusted CA certificate for server verification."),
    setting("database.ssl_client_cert", Tls, Unset, Hidden, "Client certificate for mutual TLS, paired with ssl_client_key."),
    setting("database.ssl_client_key", Tls, Unset, Hidden, "Private key paired with ssl_client_cert."),
    setting("embeddings.backend", Embedding, Disabled, Public, "Where text is encoded. Hosted backends send text to the provider."),
    setting("embeddings.model", Embedding, ModelChoice, Public, "Model used to encode text. Local uses a fixed model."),
    setting("embeddings.api_key", Hosted, EmptyKey, Hidden, "Credential for the hosted embedding service."),
    setting("embeddings.batch_size", Local, WholeInput, Public, "Maximum number of input texts per local batch."),
    setting("embeddings.cache_dir", Local, ModelCache, Public, "Directory for downloaded local model files."),
    setting("retirement.grace_hours", Always, NoSweep, Public, "Hours after defeat before a sweep may delete a belief. Zero allows immediate eligibility."),
    setting("judge.workers", Judging, WorkerLimit, Public, "Maximum simultaneous reviews. Use 1 for sequential processing."),
    setting("judge.batch_size", Judging, AllPending, Public, "How many pending reviews to select at a time."),
    setting("judge.project", Judging, AllProjects, Public, "Restrict review selection to one project."),
    setting("judge.mcp_command", Judging, McpProgram, Public, "Executable that serves tools to the judge."),
    setting("judge.mcp_args", Judging, NoArgs, Hidden, "Arguments passed to the MCP executable."),
    setting("llm.backend", Judging, Mandatory, Public, "How the judge invokes its language model."),
    setting("llm.model", Judging, Mandatory, Public, "Model requested for reviews."),
    setting("llm.reasoning_effort", CodexOnly, CliEffort, Public, "Reasoning effort requested from Codex."),
    setting("llm.provider", ApiOnly, Mandatory, Public, "API provider and request protocol."),
    setting("llm.api_key", ApiOnly, Mandatory, Hidden, "Credential for the review API."),
    setting("llm.base_url", ApiOnly, ProviderUrl, Hidden, "Base address for API requests. Custom addresses are hidden."),
    setting("llm.command", CommandOnly, Mandatory, Public, "Absolute path of the custom review executable."),
    setting("llm.args", CommandOnly, NoArgs, Hidden, "Arguments passed to the custom review command."),
    setting("email.enabled", Always, MailSwitch, Public, "Enable delivery of email notifications."),
    setting("email.host", Mail, Mandatory, Public, "Outgoing SMTP server."),
    setting("email.port", Mail, Mandatory, Public, "SMTP connection port."),
    setting("email.tls", Mail, Mandatory, Public, "Start TLS immediately or upgrade the connection with STARTTLS."),
    setting("email.from", Mail, Mandatory, Hidden, "Sender address for notifications."),
    setting("email.to", Mail, NoRecipients, Hidden, "Notification recipient list."),
    setting("email.username", Authenticated, Mandatory, Hidden, "SMTP login identity."),
    setting("email.auth", Mail, Mandatory, Public, "SMTP authentication method."),
    setting("email.password", PasswordAuth, Mandatory, Hidden, "Password for SMTP authentication."),
    setting("email.daily_report_at", Mail, NoDaily, Public, "Local time for daily statistics, in HH:MM format."),
    setting("email.timeout_seconds", Mail, MailTimeout, Public, "Seconds allowed for a delivery attempt."),
    setting("email.retry_seconds", Mail, MailRetry, Public, "Seconds between delivery attempts."),
    setting("email.max_attempts", Mail, MailAttempts, Public, "Maximum delivery attempts per notification."),
    setting("email.oauth.provider", Oauth, Mandatory, Public, "Provider that issues SMTP access tokens."),
    setting("email.oauth.client_id", Oauth, Mandatory, Hidden, "OAuth application identifier."),
    setting("email.oauth.client_secret", Oauth, Unset, Hidden, "Optional secret for the OAuth application."),
    setting("email.oauth.refresh_token", Oauth, Mandatory, Hidden, "Credential for obtaining fresh access tokens."),
    setting("email.oauth.tenant", Microsoft, Mandatory, Hidden, "Microsoft directory used for token requests."),
    setting("email.oauth.scope", Microsoft, Mandatory, Hidden, "Microsoft SMTP and offline access permissions. Google uses the existing grant."),
];

impl Checked {
    fn field(&self, key: &str) -> Option<&Value> {
        key.split('.').try_fold(&self.source, |v, k| v.get(k))
    }
    fn local(&self) -> bool {
        self.core
            .embeddings
            .as_ref()
            .is_some_and(|e| e.backend == EmbeddingBackend::Local)
    }
    fn active(&self, mode: Applies) -> bool {
        let backend = self.judge.as_ref().map(|(_, llm)| llm.backend);
        let auth = self.email.enabled.then_some(self.email.auth).flatten();
        match mode {
            Always => true,
            Passfile => self.core.database.password.is_none(),
            Tls => self.core.database.ssl_mode != SslMode::Disable,
            Embedding => self.core.embeddings.is_some(),
            Hosted => self.core.embeddings.is_some() && !self.local(),
            Local => self.local(),
            Judging => backend.is_some(),
            CodexOnly => backend == Some(Backend::Codex),
            ApiOnly => backend == Some(Backend::Api),
            CommandOnly => backend == Some(Backend::Command),
            Mail => self.email.enabled,
            Authenticated => matches!(auth, Some(Auth::Password | Auth::Oauth2)),
            PasswordAuth => auth == Some(Auth::Password),
            Oauth => auth == Some(Auth::Oauth2),
            Microsoft => {
                auth == Some(Auth::Oauth2)
                    && self
                        .email
                        .oauth
                        .as_ref()
                        .is_some_and(|o| o.provider == OAuthProvider::Microsoft)
            }
        }
    }

    fn fallback(&self, f: Fallback) -> String {
        match f {
            Mandatory => "required, missing".into(),
            LookupPassword => "PGPASSWORD if nonempty, then password file [runtime]".into(),
            LookupFile => "PGPASSFILE or $HOME/.pgpass [runtime]".into(),
            PreferTls => "prefer [default]".into(),
            SystemRoots => "system trust store [default]".into(),
            Unset => "unset".into(),
            Disabled => "disabled".into(),
            ModelChoice => "empty model name [default]".into(),
            EmptyKey => "empty credential [default]".into(),
            WholeInput => "all input texts [default]".into(),
            ModelCache => "$HOME/.cache/mimir/models [default]".into(),
            NoSweep => "unset, sweeping paused".into(),
            WorkerLimit => format!("{} [default]", self.judge.as_ref().unwrap().0.workers),
            AllPending => "all pending reviews [default]".into(),
            AllProjects => "all projects [default]".into(),
            McpProgram => format!("{} [default]", self.judge.as_ref().unwrap().0.mcp_command),
            NoArgs => "no arguments [default]".into(),
            CliEffort => "Codex CLI choice [runtime]".into(),
            ProviderUrl => format!(
                "{} [provider default]",
                self.judge
                    .as_ref()
                    .unwrap()
                    .1
                    .provider
                    .unwrap()
                    .default_base()
            ),
            MailSwitch => format!("{} [default]", self.email.enabled),
            NoRecipients => "no recipients".into(),
            MailTimeout => format!("{} [default]", self.email.timeout_seconds),
            MailRetry => format!("{} [default]", self.email.retry_seconds),
            MailAttempts => format!("{} [default]", self.email.max_attempts),
            NoDaily => "unset, daily statistics disabled".into(),
        }
    }

    fn describe(&self, s: &Setting) -> String {
        let value = self.field(s.key);
        if !self.active(s.applies) {
            return if value.is_some() {
                "inactive [file ignored]"
            } else {
                "inactive"
            }
            .into();
        }
        if matches!(s.fallback, ModelChoice) && self.local() {
            let source = if value.is_some() {
                "built in, file ignored"
            } else {
                "built in"
            };
            return format!("{} [{source}]", mimir_core::embed::HF_MODEL_ID);
        }
        let Some(value) = value else {
            return self.fallback(s.fallback);
        };
        if matches!(s.disclosure, Hidden) {
            return match value.as_array() {
                Some(items) if items.len() == 1 => "1 entry [file, hidden]".into(),
                Some(items) => format!("{} entries [file, hidden]", items.len()),
                None => "set [file, hidden]".into(),
            };
        }
        if matches!(s.fallback, ModelCache) {
            let path = value.as_str().unwrap_or_default().trim();
            return if path.is_empty() {
                self.fallback(ModelCache)
            } else {
                format!("{path:?} [file]")
            };
        }
        match value {
            Value::String(text) => format!("{text:?} [file]"),
            Value::Integer(_) | Value::Float(_) | Value::Boolean(_) => format!("{value} [file]"),
            _ => "set [file, hidden]".into(),
        }
    }
}

pub(super) fn print(config: &Checked) {
    let mut previous = None;
    for field in CATALOGUE {
        let (section, name) = field.key.rsplit_once('.').unwrap_or(("", field.key));
        if previous != Some(section) {
            let state = match section {
                "embeddings" if config.core.embeddings.is_none() => " (disabled)",
                "judge" | "llm" if config.judge.is_none() => " (disabled)",
                "email" if !config.email.enabled => " (disabled)",
                "email.oauth" if !config.active(Oauth) => " (inactive)",
                _ => "",
            };
            if section.is_empty() {
                println!("\nTop-level settings");
            } else {
                println!("\n[{section}]{state}");
            }
            previous = Some(section);
        }
        println!(
            "  {name} = {}\n    {}",
            config.describe(field),
            field.meaning
        );
    }
}
