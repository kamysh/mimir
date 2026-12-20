mod report;

use crate::judge::config::{self, JudgeConfig, LlmConfig};
use anyhow::Result;
use clap::Subcommand;
use mimir_core::{config::Config, operations};
use mimir_notifications::config::EmailConfig;
use std::path::PathBuf;

pub(super) fn upgrade_help() -> String {
    let keys = operations::RETIRED_KEYS
        .iter()
        .map(|(_, _, name)| *name)
        .collect::<Vec<_>>()
        .join("\n  ");
    format!(
        r#"Use mimir config check to explain settings and defaults without editing the file.
Use mimir config upgrade to update an existing file offline.

Upgrade adds a missing config_version and refuses unsupported versions.
Supply --log-directory PATH when logging.directory is missing. PATH must be
absolute. Supplying it also replaces a different existing directory.
Upgrade removes these obsolete settings:
  {keys}
It removes embeddings.batch_size only when zero. Omitted defaults stay omitted.

The command validates before replacing the file. It preserves comments and
creates no backup. It lists changed keys or reports that no changes were needed.
Example: mimir config upgrade --log-directory "$HOME/.local/state/mimir/logs""#
    )
}

#[derive(Subcommand)]
pub enum Command {
    /// Validate offline and explain every setting, its source and effective defaults.
    /// Credentials and command arguments stay hidden.
    #[command(after_help = super::judge::worker_help())]
    Check {
        /// File to use. Defaults to MIMIR_CONFIG or the standard Mimir config path.
        #[arg(long)]
        config: Option<PathBuf>,
    },
    /// Update the file format and remove obsolete settings offline.
    #[command(after_help = upgrade_help())]
    Upgrade {
        /// File to use. Defaults to MIMIR_CONFIG or the standard Mimir config path.
        #[arg(long)]
        config: Option<PathBuf>,
        /// Required when the configuration has no logging.directory.
        #[arg(long)]
        log_directory: Option<PathBuf>,
    },
}
struct Checked {
    source: toml::Value,
    operations: operations::Operations,
    core: Config,
    judge: Option<(JudgeConfig, LlmConfig)>,
    email: EmailConfig,
}

fn validate(path: &std::path::Path) -> Result<Checked> {
    let source = Config::read_document(path)?;
    let (core, operations) = Config::decode_document(source.clone())?;
    let judging = core.judge.is_some() || core.llm.is_some();
    if judging || core.email.is_some() {
        config::check_permissions(path)?;
    }
    let judge = judging.then(|| config::judge_sections(&core)).transpose()?;
    let email = config::email_section(&core)?;
    Ok(Checked {
        source,
        operations,
        core,
        judge,
        email,
    })
}

pub fn dispatch(command: Command) -> Result<()> {
    let (path, upgrade) = match command {
        Command::Check { config } => (config.unwrap_or_else(Config::config_path), None),
        Command::Upgrade {
            config,
            log_directory,
        } => (
            config.unwrap_or_else(Config::config_path),
            Some(log_directory),
        ),
    };
    if let Some(directory) = upgrade {
        let changes = operations::upgrade_with_report(&path, directory.as_deref(), |candidate| {
            validate(candidate).map(|_| ())
        })?;
        if changes.is_empty() {
            println!("Configuration already current. No changes made.");
        } else {
            println!("Configuration upgraded.");
            for change in changes {
                use operations::Change;
                match change {
                    Change::Added(key) => println!("  Added {key}"),
                    Change::Updated(key) => println!("  Updated {key}"),
                    Change::Removed(key) => println!("  Removed {key}"),
                }
            }
        }
        println!("Run mimir config check to see effective settings and defaults.");
        return Ok(());
    }
    let checked = validate(&path)?;
    let operations = &checked.operations;
    println!("Configuration compatible with Mimir {} (format {}).\nConfig: {}\nLogs: {} (complete append-only entries).\nNo database or model request was made.", env!("CARGO_PKG_VERSION"), operations.config_version, path.display(), operations.logging.directory.display());
    report::print(&checked);
    if let Some((judge, _)) = &checked.judge {
        let limit = judge.workers;
        println!("Judge worker limit: {limit}");
        eprintln!("{}", super::judge::CAPACITY_WARNING);
    }
    Ok(())
}
