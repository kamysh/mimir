//! Offline, per-user SessionStart integration shared by the two independent releases.
use anyhow::{bail, ensure, Context, Result};
use clap::{Args, Subcommand, ValueEnum};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::Write,
    os::unix::fs::{DirBuilderExt, PermissionsExt},
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;

mod settings;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum App {
    Mimir,
    Muninn,
}

impl App {
    fn other(self) -> Self {
        match self {
            Self::Mimir => Self::Muninn,
            Self::Muninn => Self::Mimir,
        }
    }
    fn name(self) -> &'static str {
        match self {
            Self::Mimir => "mimir",
            Self::Muninn => "muninn",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
enum Client {
    Codex,
    Claude,
}

#[derive(Args)]
pub struct Options {
    /// Select one user's client settings.
    #[arg(long, value_enum)]
    client: Client,
    /// Print an automation-friendly report.
    #[arg(long)]
    json: bool,
}

#[derive(Args)]
pub struct Change {
    #[command(flatten)]
    options: Options,
    /// Abort if the reviewed plan has changed.
    #[arg(long)]
    expect: Option<String>,
    /// Preview file changes without writing.
    #[arg(long)]
    dry_run: bool,
}

#[derive(Subcommand)]
pub enum Command {
    /// Inspect SessionStart and preview installation without writing.
    Check(Options),
    /// Install or refresh a single or combined reminder. Back up edits first.
    Install(Change),
    /// Remove this app's guidance, keeping the companion's reminder if present.
    Uninstall(Change),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Single(App),
    Combined,
}

impl Mode {
    fn name(self) -> &'static str {
        match self {
            Mode::Single(app) => app.name(),
            Mode::Combined => "combined",
        }
    }

    fn template(self) -> &'static [u8] {
        match self {
            Mode::Single(App::Mimir) => {
                include_bytes!("../../../docs/claude-code-setup/reminders/mimir.md")
            }
            Mode::Single(App::Muninn) => {
                include_bytes!("../../../docs/claude-code-setup/reminders/muninn.md")
            }
            Mode::Combined => {
                include_bytes!("../../../docs/claude-code-setup/reminders/mimir-muninn.md")
            }
        }
    }

    fn recognize(bytes: &[u8]) -> Result<Self> {
        for mode in [
            Self::Single(App::Mimir),
            Self::Single(App::Muninn),
            Self::Combined,
        ] {
            if mode.template() == bytes {
                return Ok(mode);
            }
        }
        // Exact upstream templates from Mimir 5.1 and Muninn 2.2. A partial
        // match could belong to a user who added their own guidance.
        match format!("{:x}", Sha256::digest(bytes)).as_str() {
            "41434bbfd8e188292b2c290116a7384a38b4c1fd5f563bc319257b21bf69a9b5" => {
                Ok(Self::Single(App::Mimir))
            }
            "b1b3ad1070a8570b675cd346266207157fa2db097191854f1cc1a7fbd0eab539" => {
                Ok(Self::Single(App::Muninn))
            }
            "dc2bce1640f4b8fddc7a19a9e1c6083e434b3a68cec79e8e217b3958023b49cc"
            | "a49074d6b9e1c6ecd0b641f4f81999bc96551af6cbb7182b9b2f63238eb14922" => {
                Ok(Self::Combined)
            }
            _ => bail!("Custom reminder found. Review it manually."),
        }
    }
}

struct Target {
    client: Client,
    home: PathBuf,
    root: PathBuf,
}

impl Target {
    fn resolve(client: Client) -> Result<Self> {
        let home = env::var_os("HOME")
            .map(PathBuf::from)
            .context("HOME is missing")?;
        let (key, default) = match client {
            Client::Codex => ("CODEX_HOME", ".codex"),
            Client::Claude => ("CLAUDE_CONFIG_DIR", ".claude"),
        };
        let root = env::var_os(key)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| home.join(default));
        ensure!(
            home.is_absolute() && root.is_absolute(),
            "HOME and {key} must be absolute"
        );
        Ok(Self { client, home, root })
    }

    fn has_skill(&self, app: App) -> bool {
        let rel = Path::new("skills").join(app.name()).join("SKILL.md");
        self.root.join(&rel).is_file()
            || (self.client == Client::Codex && self.home.join(".agents").join(rel).is_file())
    }

    fn plan(&self, app: App, uninstall: bool) -> Result<Plan> {
        let companion = self.has_skill(app.other());
        let mut hooks = settings::Hooks::load(self)?;
        let active = hooks.current();
        let owner = active.unwrap_or(app);
        let reminder = self.root.join(format!("{}-reminder.md", owner.name()));
        let before = read_file(&reminder)?;
        let current = before
            .as_deref()
            .filter(|b| !b.is_empty())
            .map(Mode::recognize)
            .transpose()?;
        let mut edits = Vec::new();
        let desired = if uninstall {
            match (active, current) {
                (None, _) => None,
                (_, Some(Mode::Combined)) => Some(Mode::Single(app.other())),
                (_, Some(Mode::Single(a))) if a != app => current,
                (Some(a), None) if a != app => {
                    bail!("Missing companion reminder. Inspect the hook before removing it.")
                }
                _ => {
                    hooks.remove();
                    edits.push(hooks.edit()?);
                    if before.is_some() {
                        edits.push(Edit {
                            path: reminder.clone(),
                            before: before.clone(),
                            after: None,
                        });
                    }
                    None
                }
            }
        } else if companion
            || current == Some(Mode::Combined)
            || current == Some(Mode::Single(app.other()))
            || (active == Some(app.other()) && current.is_none())
        {
            Some(Mode::Combined)
        } else {
            Some(Mode::Single(app))
        };
        // Publish text before installing a reader. On final removal, disconnect
        // the reader first. Never execute command strings taken from settings.
        if let Some(mode) = desired {
            if before.as_deref() != Some(mode.template()) {
                edits.push(Edit {
                    path: reminder.clone(),
                    before,
                    after: Some(mode.template().to_vec()),
                });
            }
            if active.is_none() {
                hooks.add(self.client, owner);
                edits.push(hooks.edit()?);
            }
        }
        let mut hash = Sha256::new();
        hash.update(app.name());
        hash.update([uninstall as u8]);
        hash.update(hooks.path.as_os_str().as_encoded_bytes());
        hash.update(hooks.raw.as_deref().unwrap_or_default());
        for edit in &edits {
            hash.update(edit.path.as_os_str().as_encoded_bytes());
            for content in [&edit.before, &edit.after] {
                hash.update([content.is_some() as u8]);
                hash.update(Sha256::digest(content.as_deref().unwrap_or_default()));
            }
        }
        let id = format!("{:x}", hash.finalize());
        let files: Vec<_> = edits
            .iter()
            .map(|e| {
                json!({
                    "path": e.path, "action": match (&e.before, &e.after) {
                        (_, None) => "remove", (None, _) => "create", _ => "update",
                    }
                })
            })
            .collect();
        let report = json!({
            "status": if edits.is_empty() {if uninstall {"absent"} else {"configured"}} else {"changes_available"},
            "client": self.client.to_possible_value().unwrap().get_name(),
            "application": app.name(), "companion_skill": companion,
            "mode": desired.map(Mode::name), "settings": hooks.path, "reminder": reminder,
            "plan": id, "changes": files, "backup": null,
            "review_codex_hook": self.client == Client::Codex && active.is_none() && desired.is_some()
        });
        Ok(Plan { id, edits, report })
    }
}

struct Edit {
    path: PathBuf,
    before: Option<Vec<u8>>,
    after: Option<Vec<u8>>,
}

struct Plan {
    id: String,
    edits: Vec<Edit>,
    report: Value,
}

fn read_file(path: &Path) -> Result<Option<Vec<u8>>> {
    match fs::symlink_metadata(path) {
        Ok(m) => ensure!(m.is_file(), "Review non-regular file {}", path.display()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e.into()),
    }
    Ok(Some(fs::read(path).with_context(|| {
        format!("Cannot read {}", path.display())
    })?))
}

impl Plan {
    fn apply(&mut self, root: &Path) -> Result<()> {
        let mut staged = Vec::new();
        let mut backup = None;
        for edit in &self.edits {
            if let Some(bytes) = &edit.before {
                if backup.is_none() {
                    let dir = tempfile::Builder::new()
                        .prefix(".session-backup-")
                        .permissions(fs::Permissions::from_mode(0o700))
                        .tempdir_in(root)?
                        .keep();
                    self.report["backup"] = json!(dir);
                    backup = Some(dir);
                }
                let dest = backup
                    .as_ref()
                    .unwrap()
                    .join(edit.path.file_name().unwrap());
                fs::write(dest, bytes)?;
            }
            staged.push(if let Some(bytes) = &edit.after {
                let mut file = NamedTempFile::new_in(root)?;
                file.write_all(bytes)?;
                if edit.before.is_some() {
                    file.as_file()
                        .set_permissions(fs::metadata(&edit.path)?.permissions())?;
                }
                file.as_file().sync_all()?;
                Some(file)
            } else {
                None
            });
        }
        for (edit, file) in self.edits.iter().zip(staged) {
            ensure!(
                read_file(&edit.path)? == edit.before,
                "File changed. Check again."
            );
            match file {
                Some(f) if edit.before.is_none() => {
                    f.persist_noclobber(&edit.path)?;
                }
                Some(f) => {
                    f.persist(&edit.path)?;
                }
                None => fs::remove_file(&edit.path)?,
            }
            ensure!(
                read_file(&edit.path)? == edit.after,
                "Verification failed for {}",
                edit.path.display()
            );
        }
        self.report["status"] = json!("applied");
        Ok(())
    }
}

impl Command {
    fn execute(&self, app: App, client: Client) -> Result<Value> {
        let target = Target::resolve(client)?;
        let uninstall = matches!(self, Self::Uninstall(_));
        let plan = target.plan(app, uninstall)?;
        let change = match self {
            Self::Check(_) => return Ok(plan.report),
            Self::Install(change) | Self::Uninstall(change) => change,
        };
        if let Some(id) = &change.expect {
            ensure!(*id == plan.id, "Plan changed. Review a fresh preview.");
        }
        if change.dry_run || plan.edits.is_empty() {
            return Ok(plan.report);
        }
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&target.root)?;
        // Serialize the two binaries without leaving a lock file in the client.
        let lock = fs::File::open(&target.root)?;
        lock.lock()?;
        let mut fresh = target.plan(app, uninstall)?;
        ensure!(fresh.id == plan.id, "Plan changed. Review a fresh preview.");
        if let Err(e) = fresh.apply(&target.root) {
            if let Some(dir) = fresh.report["backup"].as_str() {
                return Err(e.context(format!("Check backup at {dir} before retrying")));
            }
            return Err(e);
        }
        Ok(fresh.report)
    }

    pub fn run(&self, app: App) -> Result<()> {
        let opts = match self {
            Self::Check(o) => o,
            Self::Install(c) | Self::Uninstall(c) => &c.options,
        };
        let result = self.execute(app, opts.client);
        if opts.json {
            match result {
                Ok(report) => println!("{report}"),
                Err(err) => {
                    println!(
                        "{}",
                        json!({"status":"review_required","error":format!("{err:#}")})
                    );
                    return Err(err);
                }
            }
        } else {
            let report = result?;
            println!(
                "SessionStart {} ({})",
                report["status"].as_str().unwrap(),
                report["mode"].as_str().unwrap_or("none")
            );
            for edit in report["changes"].as_array().unwrap() {
                println!(
                    "{} {}",
                    edit["action"].as_str().unwrap(),
                    edit["path"].as_str().unwrap()
                );
            }
            if let Some(dir) = report["backup"].as_str() {
                println!("Backup {dir}");
            }
            if report["status"] == "changes_available" {
                println!("Plan {}", report["plan"].as_str().unwrap());
            }
            if report["review_codex_hook"] == true {
                println!("Review a new Codex hook in /hooks before relying on it.");
            }
        }
        Ok(())
    }
}
