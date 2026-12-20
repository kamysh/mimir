//! Exercise the offline binary using only synthetic settings.
use std::{fs, path::PathBuf, process::Command};
use uuid::Uuid;

struct Fixture(PathBuf);
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn check(settings: &str) -> String {
    let dir = Fixture(std::env::temp_dir().join(format!("mimir-report-{}", Uuid::new_v4())));
    fs::create_dir(&dir.0).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_mimir"))
            .env_clear()
            .env("HOME", &dir.0)
            .env("PGPASSWORD", "SENTINEL_ENV")
            .args(args)
            .output()
            .unwrap()
    };
    assert!(run(&["init", "host=127.0.0.1", "port=1"]).status.success());
    let path = dir.0.join(".config/mimir/config.toml");
    // init writes an explicit ssl_mode. Omit it to exercise the reader's fallback.
    let original = fs::read_to_string(&path)
        .unwrap()
        .replace("ssl_mode = \"prefer\"\n", "");
    let source = format!("{original}\n{settings}\n");
    fs::write(&path, &source).unwrap();
    let output = run(&["config", "check"]);
    assert_eq!(source, fs::read_to_string(&path).unwrap());
    assert!(output.status.success(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(!text.contains("SENTINEL"));
    assert!(!String::from_utf8_lossy(&output.stderr).contains("SENTINEL"));
    text
}

#[test]
fn every_catalogue_entry_has_one_explained_row() {
    let report = check("");
    let mut section = "";
    let mut actual = Vec::new();
    let mut lines = report.lines();
    while let Some(line) = lines.next() {
        if let Some(header) = line.strip_prefix('[') {
            section = header.split_once(']').unwrap().0;
        } else if let Some(field) = line.strip_prefix("  ") {
            let (key, value) = field.split_once(" = ").unwrap();
            assert!(!value.is_empty());
            let full = if section.is_empty() {
                key.into()
            } else {
                format!("{section}.{key}")
            };
            let meaning = lines.next().unwrap().trim();
            actual.push((full, meaning));
        }
    }
    let expected: Vec<_> = include_str!("../../../spec/Mimir/ConfigurationReport.lagda.md")
        .lines()
        .filter_map(|line| line.strip_prefix("  setting \""))
        .map(|line| {
            let mut parts = line.split('"');
            (parts.next().unwrap().to_owned(), parts.nth(1).unwrap())
        })
        .collect();
    assert_eq!(actual, expected);
    for item in [
        "ssl_mode = prefer [default]",
        "PGPASSWORD",
        "$HOME/.pgpass",
        "[judge] (disabled)",
        "enabled = false [default]",
        "sweeping paused",
        "[embeddings] (disabled)",
    ] {
        assert!(report.contains(item), "{item}");
    }
}

#[test]
fn active_defaults_and_overrides_follow_the_selected_backend() {
    let report = check(
        r#"
[embeddings]
backend="local"
model="SENTINEL_IGNORED"
api_key="SENTINEL_KEY"
cache_dir="  "
[judge]
mcp_args=["SENTINEL_MCP"]
[llm]
backend="api"
provider="deepseek"
model="model-a"
api_key="SENTINEL_AUTH"
[email]
enabled=true
host="smtp.invalid"
port=587
tls="starttls"
from="SENTINEL@example.test"
to=["SENTINEL@example.test"]
auth="password"
username="SENTINEL_ACCOUNT"
password="SENTINEL_PASSWORD"
[retirement]
grace_hours=0.0
"#,
    );
    for item in [
        "BAAI/bge-base-en-v1.5 [built in, file ignored]",
        "all input texts [default]",
        "$HOME/.cache/mimir/models [default]",
        "workers = 4 [default]",
        "all projects [default]",
        "mcp_command = mimir-mcp [default]",
        "all pending reviews [default]",
        "https://api.deepseek.com [provider default]",
        "timeout_seconds = 15 [default]",
        "max_attempts = 5 [default]",
        "retry_seconds = 300 [default]",
        "grace_hours = 0.0 [file]",
    ] {
        assert!(report.contains(item), "{item}");
    }
}

#[test]
fn explicit_defaults_are_distinct_and_sensitive_inputs_are_concealed() {
    let report = check(
        r#"
password="SENTINEL_DB"
ssl_mode="prefer"
ssl_client_key="SENTINEL_KEY"
[embeddings]
backend="openai"
api_key="SENTINEL_EMBED"
batch_size=13
[judge]
workers=4
[llm]
backend="command"
model="fixture"
command="/bin/false"
args=["SENTINEL_COMMAND"]
[email]
enabled=true
host="smtp.invalid"
port=465
tls="tls"
from="a@example.test"
to=["b@example.test"]
auth="oauth2"
username="SENTINEL_LOGIN"
retry_seconds=42
[email.oauth]
provider="microsoft"
tenant="SENTINEL"
scope="https://outlook.office.com/SMTP.Send offline_access"
client_id="SENTINEL_CLIENT"
client_secret="SENTINEL_SECRET"
refresh_token="SENTINEL_REFRESH"
"#,
    );
    for item in [
        "workers = 4 [file]",
        "ssl_mode = \"prefer\" [file]",
        "batch_size = inactive [file ignored]",
        "retry_seconds = 42 [file]",
        "refresh_token = set [file, hidden]",
        "args = 1 entry [file, hidden]",
    ] {
        assert!(report.contains(item), "{item}");
    }
    let api=check("[judge]\n[llm]\nbackend='api'\nmodel='model'\nprovider='openai-compatible'\napi_key='SENTINEL_KEY'\nbase_url='https://example.test/SENTINEL'");
    assert!(api.contains("base_url = set [file, hidden]"));
}
