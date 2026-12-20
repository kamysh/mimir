//! Check the user-facing entry points without a database or a running watcher.
use std::{fs, process::Command};
use uuid::Uuid;

#[test]
fn judge_and_config_help_explain_worker_selection() {
    for args in [
        &["judge", "--help"][..],
        &["judge", "watch", "--help"],
        &["config", "check", "--help"],
        &["judge", "check-config", "--help"],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_mimir"))
            .env_clear()
            .args(args)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let help = String::from_utf8(output.stdout).unwrap();
        for term in [
            "[judge]",
            "default 4",
            "two PostgreSQL connections",
            "format range",
            "1 to 65535",
            "workers = 1",
            "batch_size",
        ] {
            assert!(help.contains(term), "{args:?} missing {term}: {help}");
        }
    }
}

#[test]
fn both_init_modes_document_workers_without_enabling_reviews() {
    for args in [&["init"][..], &["init", "backend=local", "batch_size=7"]] {
        let home = std::env::temp_dir().join(format!("mimir-init-{}", Uuid::new_v4()));
        fs::create_dir(&home).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_mimir"))
            .env_clear()
            .env("HOME", &home)
            .env("PATH", std::env::var_os("PATH").unwrap())
            .env("EDITOR", "true")
            .args(args)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let text = fs::read_to_string(home.join(".config/mimir/config.toml")).unwrap();
        fs::remove_dir_all(home).unwrap();
        let config: toml::Table = toml::from_str(&text).unwrap();
        assert!(!config.contains_key("judge") && !config.contains_key("llm"));
        if args.len() > 1 {
            assert_eq!(config["embeddings"]["batch_size"].as_integer(), Some(7));
        }
        let (_, judge) = text.split_once("# [judge]").unwrap();
        assert!(judge.contains("# workers = 4"));
        assert!(judge.contains("1 to 65535"));
        assert!(judge.contains("# batch_size"));
        assert!(judge.contains("two PostgreSQL connections"));
    }
}

#[test]
fn capacity_warning_is_offline_and_preserves_exit_codes_and_json() {
    let home = std::env::temp_dir().join(format!("mimir-check-{}", Uuid::new_v4()));
    fs::create_dir(&home).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_mimir"))
            .env_clear()
            .env("HOME", &home)
            .args(args)
            .output()
            .unwrap()
    };
    assert!(run(&["init", "host=127.0.0.1", "port=1"]).status.success());
    let path = home.join(".config/mimir/config.toml");
    let base = fs::read_to_string(&path).unwrap();
    let check = || run(&["config", "check"]);
    let judge = || run(&["judge", "check-config"]);
    let plain = check();
    assert!(plain.status.success() && plain.stderr.is_empty());
    assert!(!String::from_utf8_lossy(&plain.stdout).contains("Judge worker limit"));
    let configure = |setting: &str| {
        fs::write(
            &path,
            format!("{base}\n[judge]\n{setting}\n[llm]\nbackend='claude-code'\nmodel='fixture'\n"),
        )
        .unwrap()
    };
    for (setting, limit) in [
        ("", 4),
        ("workers=1", 1),
        ("workers=98", 98),
        ("workers=65535", 65535),
    ] {
        configure(setting);
        let text = check();
        let json = judge();
        for result in [&text, &json] {
            assert!(result.status.success(), "{result:?}");
            let warning = String::from_utf8_lossy(&result.stderr);
            assert!(warning.contains("two PostgreSQL connections"));
            assert!(warning.contains("peak usage"));
            assert!(!String::from_utf8_lossy(&result.stdout).contains("Warning"));
        }
        assert!(String::from_utf8_lossy(&text.stdout)
            .contains(&format!("Judge worker limit: {limit}\n")));
        assert_eq!(
            serde_json::from_slice::<serde_json::Value>(&json.stdout).unwrap(),
            serde_json::json!({"status":"valid","schema_version":1})
        );
    }
    configure("workers=0");
    for (output, code) in [(check(), 1), (judge(), 2)] {
        assert_eq!(output.status.code(), Some(code));
        assert!(!String::from_utf8_lossy(&output.stderr).contains("Warning"));
        assert!(!String::from_utf8_lossy(&output.stdout).contains("Judge worker limit"));
    }
    fs::remove_dir_all(home).unwrap();
}
