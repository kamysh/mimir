use anyhow::Result;
use clap::Subcommand;
use mimir_core::{config::Config, operations};
use std::path::PathBuf;
#[derive(Subcommand)]
pub enum Command {
    /// Validate required settings offline, without running the judge.
    Check {
        #[arg(long)]
        config: Option<PathBuf>,
    },
    /// Upgrade operational metadata, preserving credentials and other settings.
    Upgrade {
        #[arg(long)]
        config: Option<PathBuf>,
        /// Required when the configuration has no logging.directory.
        #[arg(long)]
        log_directory: Option<PathBuf>,
    },
}
fn validate(path: &std::path::Path) -> Result<()> {
    let core = Config::load_from_path(path)?;
    if core.judge.is_some() || core.llm.is_some() {
        super::judge::config::load(Some(path))?;
    } else if core.email.is_some() {
        super::judge::config::load_email(Some(path))?;
    }
    Ok(())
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
        operations::upgrade_checked(&path, directory.as_deref(), validate)?;
    }
    validate(&path)?;
    let (_, operations) = Config::load_with_operations(&path)?;
    println!("Configuration compatible with Mimir {} (format {}).\nConfig: {}\nLogs: {} (complete append-only entries).\nNo database or model request was made.", env!("CARGO_PKG_VERSION"), operations.config_version, path.display(), operations.logging.directory.display());
    Ok(())
}
