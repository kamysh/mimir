//! Offline CLI behavior. Each test owns a disposable home with no database or tools on PATH.
use serde_json::{json, Value};
use std::{fs, path::PathBuf, process::Command};

const BIN: &str = env!("CARGO_BIN_EXE_mimir");
const APP: &str = "mimir";
const OTHER: &str = "muninn";

struct Fixture {
    home: PathBuf,
    root: PathBuf,
    client: &'static str,
    config: PathBuf,
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.home).unwrap();
    }
}

impl Fixture {
    fn new(client: &'static str) -> Self {
        let home =
            std::env::temp_dir().join(format!("offline integration {}", uuid::Uuid::new_v4()));
        fs::create_dir(&home).unwrap();
        let root = home.join("custom client");
        let config = root.join(if client == "codex" {
            "hooks.json"
        } else {
            "settings.json"
        });
        Self {
            home,
            root,
            client,
            config,
        }
    }

    fn invoke(&self, args: &[&str], ok: bool) -> Value {
        let out = Command::new(BIN)
            .env_clear()
            .env("HOME", &self.home)
            .env("PATH", "")
            .env("CODEX_HOME", &self.root)
            .env("CLAUDE_CONFIG_DIR", &self.root)
            .arg("integration")
            .args(args)
            .args(["--client", self.client, "--json"])
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{out:?}");
        let v: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|_| panic!("{out:?}"));
        if !ok {
            assert_eq!(v["status"], "review_required");
        }
        v
    }

    fn settings(&self) -> Value {
        serde_json::from_slice(&fs::read(&self.config).unwrap()).unwrap()
    }

    fn reminder(&self) -> PathBuf {
        self.root.join(format!("{APP}-reminder.md"))
    }
}

#[test]
fn preview_install_repair_remove_and_repeat() {
    for client in ["codex", "claude"] {
        let f = Fixture::new(client);
        let check = f.invoke(&["check"], true);
        assert_eq!(check["status"], "changes_available");
        assert_eq!(check, f.invoke(&["install", "--dry-run"], true));
        assert!(!f.root.exists());
        assert_eq!(
            f.invoke(
                &["install", "--expect", check["plan"].as_str().unwrap()],
                true
            )["status"],
            "applied"
        );
        let settings = fs::read(&f.config).unwrap();
        let text = fs::read(f.reminder()).unwrap();
        assert!(!text.is_empty());
        assert_eq!(f.invoke(&["install"], true)["status"], "configured");
        assert_eq!(f.invoke(&["check"], true)["mode"], APP);
        assert_eq!(fs::read_dir(&f.root).unwrap().count(), 2);
        let doc = f.settings();
        let cmd = doc["hooks"]["SessionStart"][0]["hooks"][0]["command"]
            .as_str()
            .unwrap();
        let res = Command::new("/bin/sh")
            .env_clear()
            .env("HOME", &f.home)
            .env("CODEX_HOME", &f.root)
            .env("CLAUDE_CONFIG_DIR", &f.root)
            .args(["-c", cmd])
            .output()
            .unwrap();
        assert!(res.status.success());
        assert_eq!(res.stdout, text);
        fs::remove_file(f.reminder()).unwrap();
        f.invoke(&["install"], true);
        assert_eq!(fs::read(f.reminder()).unwrap(), text);
        assert_eq!(fs::read(&f.config).unwrap(), settings);
        let remove = f.invoke(&["uninstall", "--dry-run"], true);
        assert!(f.reminder().exists());
        f.invoke(
            &["uninstall", "--expect", remove["plan"].as_str().unwrap()],
            true,
        );
        assert!(!f.reminder().exists());
        assert_eq!(f.settings(), json!({}));
        assert_eq!(f.invoke(&["uninstall"], true)["status"], "absent");
    }
}

#[test]
fn companion_keeps_one_hook_and_original_settings_survive() {
    for client in ["codex", "claude"] {
        let f = Fixture::new(client);
        fs::create_dir(&f.root).unwrap();
        let old = json!({"permissions":{"allow":["original"]},
            "hooks":{"SessionStart":[{"matcher":"resume","hooks":[{"type":"command","command":"echo existing"}]}],
            "PreToolUse":[{"hooks":[]}]}});
        let bytes = serde_json::to_vec(&old).unwrap();
        fs::write(&f.config, &bytes).unwrap();
        let result = f.invoke(&["install"], true);
        let backup = PathBuf::from(result["backup"].as_str().unwrap());
        assert_eq!(
            fs::read(backup.join(f.config.file_name().unwrap())).unwrap(),
            bytes
        );
        let installed = f.settings();
        assert_eq!(installed["permissions"], old["permissions"]);
        assert_eq!(installed["hooks"]["PreToolUse"], old["hooks"]["PreToolUse"]);
        assert_eq!(
            installed["hooks"]["SessionStart"].as_array().unwrap().len(),
            2
        );
        let skill = if client == "codex" {
            f.home.join(".agents")
        } else {
            f.root.clone()
        }
        .join("skills")
        .join(OTHER);
        fs::create_dir_all(&skill).unwrap();
        fs::write(skill.join("SKILL.md"), "fixture").unwrap();
        assert_eq!(f.invoke(&["install"], true)["mode"], "combined");
        assert_eq!(f.settings(), installed);
        assert_eq!(f.invoke(&["uninstall"], true)["mode"], OTHER);
        assert_eq!(f.settings(), installed);
        assert_eq!(f.invoke(&["uninstall"], true)["status"], "absent");
        assert!(fs::read_to_string(f.reminder()).unwrap().contains(OTHER));
    }
}

#[test]
fn refuse_stale_plan_custom_text_and_ambiguous_settings() {
    let f = Fixture::new("codex");
    let check = f.invoke(&["check"], true);
    fs::create_dir(&f.root).unwrap();
    fs::write(&f.config, "{}").unwrap();
    f.invoke(
        &["install", "--expect", check["plan"].as_str().unwrap()],
        false,
    );
    assert!(!f.reminder().exists());
    for bad in [
        r#"{"hooks":{}, "hooks":{}}"#,
        "{",
        r#"{"disableAllHooks":true}"#,
        r#"{"hooks":{"SessionStart":[{"hooks":[{"type":"command","command":"custom-mimir"}]}]}}"#,
    ] {
        fs::write(&f.config, bad).unwrap();
        f.invoke(&["install"], false);
        assert_eq!(fs::read_to_string(&f.config).unwrap(), bad);
    }
    fs::write(&f.config, "{}").unwrap();
    let toml = f.root.join("config.toml");
    fs::write(
        &toml,
        "[[hooks.SessionStart]]\ncommand = 'cat muninn-reminder.md'",
    )
    .unwrap();
    f.invoke(&["install"], false);
    fs::remove_file(&toml).unwrap();
    f.invoke(&["install"], true);
    let mut doc = f.settings();
    let groups = doc["hooks"]["SessionStart"].as_array_mut().unwrap();
    groups.push(groups[0].clone());
    fs::write(&f.config, doc.to_string()).unwrap();
    f.invoke(&["install"], false);
    doc["hooks"]["SessionStart"].as_array_mut().unwrap().pop();
    fs::write(&f.config, doc.to_string()).unwrap();
    fs::write(f.reminder(), "custom instructions").unwrap();
    for action in ["install", "uninstall"] {
        f.invoke(&[action], false);
    }
    assert_eq!(
        fs::read_to_string(f.reminder()).unwrap(),
        "custom instructions"
    );
    fs::remove_file(f.reminder()).unwrap();
    std::os::unix::fs::symlink(&toml, f.reminder()).unwrap();
    f.invoke(&["install"], false);
    assert!(!toml.exists());
}
