//! File-based startup compatibility and complete append-only operational logging.
//! Contracts: OperationalConfiguration, ConfigurationProtocol, OperationalLogProtocol.
use anyhow::{ensure, Context, Result};
use serde::{Deserialize, Serialize};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::{
    fs::{self, File, OpenOptions},
    io::{self, Write},
    path::{Path, PathBuf},
};
use toml_edit::{
    visit::{self, Visit},
    Decor, Item, RawString, TableLike,
};

pub const CONFIG_VERSION: u32 = 1;
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Logging {
    pub directory: PathBuf,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Operations {
    pub config_version: u32,
    pub logging: Logging,
}

impl Operations {
    pub fn decode(value: &toml::Value) -> Result<Self> {
        let version = value.get("config_version").and_then(toml::Value::as_integer)
            .context("config_version is required: run `mimir config upgrade --log-directory /absolute/path/to/logs`")?;
        ensure!(version == i64::from(CONFIG_VERSION), "unsupported config_version {version}; this binary supports {CONFIG_VERSION}. Run `mimir config check`; do not downgrade a newer configuration");
        let table = value.get("logging").context("logging.directory is required: run `mimir config upgrade --log-directory /absolute/path/to/logs`")?;
        let directory = table
            .get("directory")
            .and_then(toml::Value::as_str)
            .context("logging.directory must be an absolute directory path")?;
        ensure!(
            !directory.trim().is_empty() && Path::new(directory).is_absolute(),
            "logging.directory must be a nonempty absolute path"
        );
        for retired in ["max_file_bytes", "retained_files"] {
            ensure!(table.get(retired).is_none(), "Remove logging.{retired}, or run `mimir config upgrade`: operational logs no longer have size or retention ceilings");
        }
        Ok(Self {
            config_version: CONFIG_VERSION,
            logging: Logging {
                directory: directory.into(),
            },
        })
    }
    pub fn defaults() -> Result<Self> {
        let base = std::env::var_os("XDG_STATE_HOME")
            .map(PathBuf::from)
            .or_else(|| std::env::var_os("HOME").map(|p| PathBuf::from(p).join(".local/state")))
            .context("HOME or XDG_STATE_HOME is required to select a log directory")?;
        ensure!(base.is_absolute(), "XDG_STATE_HOME/HOME must be absolute");
        Ok(Self {
            config_version: CONFIG_VERSION,
            logging: Logging {
                directory: base.join("mimir/logs"),
            },
        })
    }
    pub fn header(&self) -> Result<String> {
        Ok(toml::to_string_pretty(self)?)
    }
}

/// Preserve comments and all unrelated tables. Reject malformed/future input
/// before writing; prepare a private owned temporary file and atomically replace.
pub fn upgrade(path: &Path, directory: Option<&Path>) -> Result<()> {
    upgrade_checked(path, directory, |_| Ok(()))
}

pub fn upgrade_checked(
    path: &Path,
    directory: Option<&Path>,
    validate: impl FnOnce(&Path) -> Result<()>,
) -> Result<()> {
    upgrade_with_report(path, directory, validate).map(|_| ())
}

/// Only names from the fixed migration plan can enter a successful report.
#[derive(Debug, PartialEq, Eq)]
pub enum Change {
    Added(&'static str),
    Updated(&'static str),
    Removed(&'static str),
}

pub const RETIRED_KEYS: &[(&str, &str, &str)] = &[
    ("llm", "timeout_seconds", "llm.timeout_seconds"),
    ("llm", "max_calls", "llm.max_calls"),
    ("llm", "max_output_tokens", "llm.max_output_tokens"),
    ("llm", "max_budget_usd", "llm.max_budget_usd"),
    ("logging", "max_file_bytes", "logging.max_file_bytes"),
    ("logging", "retained_files", "logging.retained_files"),
];

// Only inspect TOML decorations. A '#' inside a string can be part of a secret.
#[derive(Default)]
struct Detached(String);

impl Detached {
    fn collect(&mut self, raw: Option<&RawString>) {
        if let Some(text) = raw.and_then(RawString::as_str) {
            for line in text
                .lines()
                .filter(|line| line.trim_start().starts_with('#'))
            {
                self.0.push_str(line);
                self.0.push('\n');
            }
        }
    }

    fn decor(&mut self, d: &Decor) {
        self.collect(d.prefix());
        self.collect(d.suffix());
    }

    fn key(&mut self, table: &dyn TableLike, name: &str) {
        if let Some(key) = table.key(name) {
            self.decor(key.leaf_decor());
            self.decor(key.dotted_decor());
        }
    }
}

impl<'doc> Visit<'doc> for Detached {
    fn visit_table(&mut self, table: &'doc toml_edit::Table) {
        self.decor(table.decor());
        visit::visit_table(self, table);
    }
    fn visit_table_like(&mut self, table: &'doc dyn TableLike) {
        for (key, item) in table.iter() {
            self.key(table, key);
            self.visit_item(item);
        }
    }
    fn visit_value(&mut self, value: &'doc toml_edit::Value) {
        self.collect(value.decor().prefix());
        visit::visit_value(self, value);
        self.collect(value.decor().suffix());
    }
    fn visit_array(&mut self, array: &'doc toml_edit::Array) {
        visit::visit_array(self, array);
        self.collect(Some(array.trailing()));
    }
}

pub fn upgrade_with_report(
    path: &Path,
    directory: Option<&Path>,
    validate: impl FnOnce(&Path) -> Result<()>,
) -> Result<Vec<Change>> {
    let original = fs::read_to_string(path).context("unable to read configuration")?;
    let mut document: toml_edit::DocumentMut = original
        .parse()
        .map_err(|_| anyhow::anyhow!("invalid Mimir config TOML; no changes made"))?;
    let mut changes = Vec::new();
    let mut detached = Detached::default();
    if let Some(version) = document.get("config_version") {
        ensure!(
            version.as_integer() == Some(i64::from(CONFIG_VERSION)),
            "unsupported config_version; no changes made (automatic downgrades are forbidden)"
        );
    } else {
        document["config_version"] = toml_edit::value(i64::from(CONFIG_VERSION));
        changes.push(Change::Added("config_version"));
    }

    if let Some(logging) = document.get("logging") {
        ensure!(
            logging.is_table_like(),
            "logging must be a TOML table; no changes made"
        );
    }
    if let Some(directory) = directory {
        let requested = directory.to_str().context("log directory must be UTF-8")?;
        if !document.contains_key("logging") {
            document["logging"] = Item::Table(toml_edit::Table::new());
        }
        let logging = document["logging"]
            .as_table_like_mut()
            .context("invalid logging table")?;
        if let Some(current) = logging.get_mut("directory") {
            if current.as_str() != Some(requested) {
                let mut replacement = toml_edit::Value::from(requested);
                if let Some(value) = current.as_value() {
                    *replacement.decor_mut() = value.decor().clone();
                    visit::visit_value(&mut detached, value);
                } else {
                    detached.visit_item(current);
                }
                *current = Item::Value(replacement);
                changes.push(Change::Updated("logging.directory"));
            }
        } else {
            logging.insert("directory", toml_edit::value(requested));
            changes.push(Change::Added("logging.directory"));
        }
    }
    for &(section, key, name) in RETIRED_KEYS
        .iter()
        .chain([("embeddings", "batch_size", "embeddings.batch_size")].iter())
    {
        let Some(table) = document.get_mut(section).and_then(Item::as_table_like_mut) else {
            continue;
        };
        if section == "embeddings" && table.get(key).and_then(Item::as_integer) != Some(0) {
            continue;
        }
        detached.key(table, key);
        if let Some(removed) = table.remove(key) {
            detached.visit_item(&removed);
            changes.push(Change::Removed(name));
        }
    }
    if changes.is_empty() {
        // Do not reserialize an already current file, even to normalize whitespace.
        crate::config::Config::load_from_path(path)?;
        validate(path)?;
        return Ok(changes);
    }
    let mut content = document.to_string();
    if !detached.0.is_empty() {
        if !content.ends_with('\n') {
            content.push('\n');
        }
        content.push_str(&detached.0);
    }
    let parsed: toml::Value =
        toml::from_str(&content).map_err(|_| anyhow::anyhow!("invalid upgraded config TOML"))?;
    crate::config::Config::decode_document(parsed)?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let temporary = parent.join(format!(".mimir-config-{}.tmp", uuid::Uuid::new_v4()));
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    options.mode(0o600);
    let mut file = options
        .open(&temporary)
        .context("cannot create private configuration update")?;
    let mut owned = true;
    let result = (|| -> Result<()> {
        file.write_all(content.as_bytes())?;
        file.sync_all()?;
        validate(&temporary)?;
        ensure!(
            fs::read_to_string(path)? == original,
            "configuration changed during upgrade; retry after completing the other edit"
        );
        fs::rename(&temporary, path)?;
        owned = false;
        File::open(parent)?.sync_all()?;
        Ok(())
    })();
    if result.is_err() && owned {
        let _ = fs::remove_file(&temporary);
    }
    result.context("configuration upgrade failed; inspect `mimir config check` before retrying")?;
    Ok(changes)
}

fn append_entry<W: Write>(
    file: &mut W,
    bytes: &[u8],
    restore: impl FnOnce(&mut W) -> io::Result<()>,
) -> io::Result<()> {
    if let Err(error) = file.write_all(bytes) {
        restore(file).map_err(|cleanup| io::Error::other(format!("Log append failed: {error}. Restoring the original log length also failed: {cleanup}")))?;
        return Err(error);
    }
    Ok(())
}

impl Logging {
    pub fn prepare(&self) -> Result<()> {
        let mut builder = fs::DirBuilder::new();
        builder.recursive(true);
        #[cfg(unix)]
        builder.mode(0o700);
        builder
            .create(&self.directory)
            .context("cannot create logging.directory")?;
        // Opening the lock verifies writability before application activity.
        self.lock()?;
        Ok(())
    }
    fn open(&self, path: &Path, append: bool) -> io::Result<File> {
        let mut options = OpenOptions::new();
        options
            .create(true)
            .write(true)
            .append(append)
            .truncate(!append);
        #[cfg(unix)]
        options.mode(0o600);
        options.open(path)
    }
    fn lock(&self) -> io::Result<File> {
        let file = self.open(&self.directory.join("mimir-log.lock"), true)?;
        file.lock()?;
        Ok(file)
    }
    pub fn write(&self, bytes: &[u8]) -> io::Result<()> {
        let _lock = self.lock()?;
        let current = self.directory.join("mimir.log");
        let mut file = self.open(&current, true)?;
        let original_length = file.metadata()?.len();
        append_entry(&mut file, bytes, |file| file.set_len(original_length))
    }
    pub fn event(&self, component: &str, message: &str) -> Result<()> {
        self.write(
            format!(
                "{} {component}: {message}\n",
                chrono::Utc::now().to_rfc3339()
            )
            .as_bytes(),
        )?;
        Ok(())
    }
}

/// Tracing builds one complete event buffer; Drop publishes it under the same
/// process-independent lock as judge events. Never duplicate errors to stderr.
pub struct LogWriter {
    logging: Logging,
    buffer: Vec<u8>,
}
impl LogWriter {
    pub fn new(logging: Logging) -> Self {
        Self {
            logging,
            buffer: Vec::new(),
        }
    }
}
impl Write for LogWriter {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.buffer.extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        if !self.buffer.is_empty() {
            // A failed restoration can leave a prefix behind. Drop must
            // never replay the entry when an explicit flush returns an error.
            let result = self.logging.write(&self.buffer);
            self.buffer.clear();
            result?;
        }
        Ok(())
    }
}
impl Drop for LogWriter {
    fn drop(&mut self) {
        if let Err(error) = self.flush() {
            eprintln!("Operational logging unavailable: {error}; business operations continue");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const DB: &str = "# preserve this comment\n[database]\nhost='localhost'\nport=5432\ndbname='mimir'\nuser='mimir'\npassword='test-only-secret' # preserve this too\n";
    #[test]
    fn semantic_upgrade_failure_preserves_original_bytes() {
        let dir = directory();
        let path = dir.join("config.toml");
        let invalid = format!("{DB}[retirement]\ngrace_hours=-1.0\n");
        fs::write(&path, &invalid).unwrap();
        assert!(upgrade(&path, Some(&dir.join("logs"))).is_err());
        assert_eq!(fs::read_to_string(&path).unwrap(), invalid);
        fs::write(&path, DB).unwrap();
        assert!(
            upgrade_checked(&path, Some(&dir.join("logs")), |_| anyhow::bail!(
                "invalid judge"
            ))
            .is_err()
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), DB);
        fs::remove_dir_all(dir).unwrap();
    }
    fn directory() -> PathBuf {
        let p = std::env::temp_dir().join(format!("mimir-operations-{}", uuid::Uuid::new_v4()));
        fs::create_dir(&p).unwrap();
        p
    }
    #[test]
    fn upgrade_preserves_settings_is_idempotent_and_refuses_future_format() {
        let dir = directory();
        let path = dir.join("config.toml");
        fs::write(&path, DB).unwrap();
        assert!(crate::config::Config::load_from_path(&path)
            .unwrap_err()
            .to_string()
            .contains("config_version"));
        upgrade(&path, Some(&dir.join("logs"))).unwrap();
        let first = fs::read_to_string(&path).unwrap();
        assert!(first.contains(DB));
        let (config, operations) = crate::config::Config::load_with_operations(&path).unwrap();
        assert_eq!(
            config.database.password.as_deref(),
            Some("test-only-secret")
        );
        assert_eq!(operations.config_version, 1);
        upgrade(&path, None).unwrap();
        assert_eq!(fs::read_to_string(&path).unwrap(), first);
        let future = first.replace("config_version = 1", "config_version = 2");
        fs::write(&path, &future).unwrap();
        assert!(upgrade(&path, None).is_err());
        assert!(crate::config::Config::load_from_path(&path).is_err());
        assert_eq!(fs::read_to_string(&path).unwrap(), future);
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
        fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn upgrade_removes_only_retired_model_limits() {
        let dir = directory();
        let path = dir.join("config.toml");
        fs::write(&path, format!("{DB}\n[llm]\nbackend='codex'\nmodel='chosen' # keep model\nargs=['a','b']\ntimeout_seconds=300\nmax_calls=20\nmax_output_tokens=4096\nmax_budget_usd=1.0\n[email]\ntimeout_seconds=42\nretry_seconds=90\nmax_attempts=7\n")).unwrap();
        upgrade(&path, Some(&dir.join("logs"))).unwrap();
        let first = fs::read_to_string(&path).unwrap();
        let value: toml::Value = toml::from_str(&first).unwrap();
        assert_eq!(value["llm"]["model"].as_str(), Some("chosen"));
        assert!(first.contains("# keep model"));
        assert!(first.contains(DB));
        assert_eq!(value["llm"]["args"].as_array().unwrap().len(), 2);
        assert_eq!(value["email"]["timeout_seconds"].as_integer(), Some(42));
        assert_eq!(value["email"]["retry_seconds"].as_integer(), Some(90));
        assert_eq!(value["email"]["max_attempts"].as_integer(), Some(7));
        for key in [
            "timeout_seconds",
            "max_calls",
            "max_output_tokens",
            "max_budget_usd",
        ] {
            assert!(value["llm"].get(key).is_none());
        }
        upgrade(&path, None).unwrap();
        assert_eq!(fs::read_to_string(&path).unwrap(), first);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn required_directory_and_retention_bounds_are_enforced() {
        for metadata in [
            "config_version=1\n",
            "config_version=1\n[logging]\ndirectory='relative'\n",
            "config_version=1\n[logging]\ndirectory='/tmp/logs'\nretained_files=0\n",
            "config_version=1\n[logging]\ndirectory='/tmp/logs'\nmax_file_bytes=16777217\n",
        ] {
            assert!(Operations::decode(&toml::from_str::<toml::Value>(metadata).unwrap()).is_err());
        }
    }
    #[test]
    fn failed_restoration_reports_both_errors_and_never_replays() {
        let mut buf = [0u8; 2];
        let error = append_entry(&mut &mut buf[..], b"long", |_| {
            Err(io::Error::other("restore denied"))
        })
        .unwrap_err();
        assert_eq!(&buf, b"lo");
        assert!(error.to_string().contains("Log append failed"));
        assert!(error.to_string().contains("restore denied"));

        let dir = directory();
        let logging = Logging {
            directory: dir.clone(),
        };
        fs::remove_dir(&dir).unwrap();
        let mut writer = LogWriter::new(logging.clone());
        writer.write_all(b"first").unwrap();
        assert!(writer.flush().is_err());
        logging.prepare().unwrap();
        writer.write_all(b"second").unwrap();
        drop(writer);
        assert_eq!(fs::read(dir.join("mimir.log")).unwrap(), b"second");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn concurrent_repeated_errors_retain_complete_entries() {
        let dir = directory();
        let logging = Logging {
            directory: dir.clone(),
        };
        logging.prepare().unwrap();
        std::thread::scope(|scope| {
            for worker in 0..4 {
                let logging = logging.clone();
                scope.spawn(move || {
                    for n in 0..80 {
                        logging
                            .event(
                                "test",
                                &format!("worker {worker} error {n}: {}", "x".repeat(8000)),
                            )
                            .unwrap();
                    }
                });
            }
        });
        let content = fs::read_to_string(dir.join("mimir.log")).unwrap();
        assert_eq!(content.lines().count(), 320);
        for worker in 0..4 {
            for n in 0..80 {
                assert!(
                    content.contains(&format!("worker {worker} error {n}: {}", "x".repeat(8000)))
                );
            }
        }
        logging.event("test", "last error").unwrap();
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 2);
        fs::remove_dir_all(dir).unwrap();
    }
}
