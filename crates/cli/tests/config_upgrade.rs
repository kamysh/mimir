//! Exercise the CLI only on private, disposable TOML files.
use std::{fs, os::unix::fs::MetadataExt, path::PathBuf, process::Command};
use uuid::Uuid;

const DB:&str="[database]\nhost='localhost'\nport=1\nuser='fixture'\ndbname='unused'\npassword='PRIVATE#password' # database note\n";

struct Fixture(PathBuf);
impl Fixture {
    fn new(text: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("mimir-upgrade-{}", Uuid::new_v4()));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("config.toml");
        fs::write(&path, text).unwrap();
        Self(path)
    }
    fn read(&self) -> String {
        fs::read_to_string(&self.0).unwrap()
    }
    fn run(&self, args: &[&str], ok: bool) -> String {
        let output = Command::new(env!("CARGO_BIN_EXE_mimir"))
            .env_clear()
            .env("HOME", self.0.parent().unwrap())
            .env("MIMIR_CONFIG", &self.0)
            .arg("config")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(output.status.success(), ok, "{output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        let err = String::from_utf8(output.stderr).unwrap();
        assert!(!text.contains("PRIVATE") && !err.contains("PRIVATE"));
        if !ok {
            assert!(text.is_empty());
        }
        text
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(self.0.parent().unwrap()).unwrap();
    }
}

#[test]
fn upgrade_preserves_comments_and_reports_only_real_edits() {
    let f = Fixture::new(&format!(
        r#"# header
config_version = 1 # format note
[logging]
directory = '/PRIVATE-old' # directory note
# logging note
max_file_bytes=200 # old size
retained_files=2 # duplicate
{DB}
[embeddings]
backend="local"
batch_size=0 # old batch
[judge]
workers=2 # workers note
[llm]
backend='codex'
model='fixture'
# model limit
max_calls=5 # duplicate
max_output_tokens=30
max_budget_usd=1
timeout_seconds=5
[email]
timeout_seconds=42
"#
    ));
    let args = ["upgrade", "--log-directory", "/PRIVATE-new"];
    let output = f.run(&args, true);
    let text = f.read();
    assert!(text.contains("config_version = 1 # format note"));
    assert!(text.contains("directory = \"/PRIVATE-new\" # directory note"));
    assert!(text.contains(DB));
    for comment in [
        "# header",
        "# logging note",
        "# old size",
        "# old batch",
        "# workers note",
        "# model limit",
    ] {
        assert_eq!(text.matches(comment).count(), 1, "{comment}");
    }
    assert_eq!(text.matches("# duplicate").count(), 2);
    let value: toml::Value = toml::from_str(&text).unwrap();
    assert_eq!(value["email"]["timeout_seconds"].as_integer(), Some(42));
    assert_eq!(value["judge"]["workers"].as_integer(), Some(2));
    assert!(output.contains("Updated logging.directory"));
    assert!(!output.contains("config_version"));
    for key in [
        "llm.max_calls",
        "llm.timeout_seconds",
        "llm.max_output_tokens",
        "llm.max_budget_usd",
        "logging.max_file_bytes",
        "logging.retained_files",
        "embeddings.batch_size",
    ] {
        assert!(output.contains(&format!("Removed {key}\n")), "{output}");
        let (section, name) = key.split_once('.').unwrap();
        assert!(value[section].get(name).is_none());
    }
    let before = fs::metadata(&f.0).unwrap();
    assert!(f.run(&args, true).contains("already current"));
    assert_eq!(f.read(), text);
    let after = fs::metadata(&f.0).unwrap();
    assert_eq!(before.ino(), after.ino());
    assert_eq!(before.modified().unwrap(), after.modified().unwrap());
}

#[test]
fn missing_fields_fail_safely_then_upgrade_without_materializing_defaults() {
    let f = Fixture::new(DB);
    f.run(&["upgrade"], false);
    f.run(&["upgrade", "--log-directory", "relative"], false);
    assert_eq!(f.read(), DB);
    let summary = f.run(&["upgrade", "--log-directory", "/PRIVATE"], true);
    assert!(
        summary.contains("Added config_version") && summary.contains("Added logging.directory")
    );
    assert!(!f.read().contains("[judge]"));
    for invalid in [
        format!("config_version=99\n{DB}"),
        format!("{DB}[judge]\nworkers=0\n[llm]\nbackend='codex'\nmodel='test'"),
        "broken = [".into(),
    ] {
        fs::write(&f.0, &invalid).unwrap();
        f.run(&["upgrade", "--log-directory", "/PRIVATE"], false);
        assert_eq!(f.read(), invalid);
        assert_eq!(fs::read_dir(f.0.parent().unwrap()).unwrap().count(), 1);
    }
}

#[test]
fn current_file_without_final_newline_is_untouched() {
    let original = format!(
        "config_version=1 # same\nlogging={{directory='/PRIVATE'}} # inline table\n{}",
        DB.trim_end()
    );
    let f = Fixture::new(&original);
    assert!(f
        .run(&["upgrade", "--log-directory", "/PRIVATE"], true)
        .contains("already current"));
    assert_eq!(f.read(), original);
    f.run(&["upgrade", "--log-directory", "/PRIVATE-next"], true);
    assert!(f.read().contains("# inline table"));
}

#[test]
fn both_help_paths_explain_upgrade_without_reading_config() {
    let f = Fixture::new("invalid TOML PRIVATE");
    for (help, flag) in [
        (&["help"][..], &["--help"][..]),
        (&["help", "upgrade"], &["upgrade", "--help"]),
    ] {
        let text = f.run(help, true);
        assert_eq!(text, f.run(flag, true));
        for term in [
            "config check",
            "config_version",
            "--log-directory",
            "llm.max_calls",
            "logging.retained_files",
            "embeddings.batch_size",
            "only when zero",
            "no backup",
        ] {
            assert!(text.contains(term), "{term}");
        }
    }
    assert_eq!(f.read(), "invalid TOML PRIVATE");
}
