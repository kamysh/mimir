mod api;
mod attempt_control;
mod browser;
mod cases;
pub mod config;
mod config_events;
mod contract;
mod diagnose;
mod digest;
mod evidence;
mod harness;
mod interaction;
mod lifecycle;
mod lifecycle_table;
mod mailbox;
mod mcp;
mod notification;
mod parallel;
mod process;
mod recovery;
mod repair;
mod runner;
mod state;
mod transcript;
mod watcher;
mod window;

/// Shared policy for both provider APIs and external harnesses. The host still
/// validates scope and revisions; these instructions govern evidence attribution.
const PREPARE_REVIEW_TOOL: &str = "prepare_review";

fn review_guidance(
    selected: &mimir_core::learning::ExperienceState,
    tools: &[serde_json::Value],
) -> String {
    let operation = contract::guidance(tools);
    format!(
        "{operation}\n{}\n{}",
        include_str!("review-guidance.txt"),
        evidence::guidance(&selected.experience)
    )
}

use clap::Subcommand;
use serde_json::json;
use std::path::PathBuf;

const INVALID_CONFIG: i32 = 2;
const UNAVAILABLE: i32 = 5;
const INCOMPLETE: i32 = 3;

pub(super) const CAPACITY_WARNING: &str =
    "Warning: Each active review can use two PostgreSQL connections. Leave capacity
for the watcher, other clients and spikes in demand. The safe worker count
depends on your database settings and peak usage. Offline validation cannot
verify available capacity.";

pub(super) fn worker_help() -> String {
    format!(
        "Under [judge] in config.toml, set workers to limit concurrent reviews
(default 4, format range 1 to 65535). Use workers = 1 for sequential reviews.
Set batch_size to limit how many reviews the judge selects at a time.
Omit batch_size to select all pending reviews.

{CAPACITY_WARNING}"
    )
}

#[derive(Subcommand)]
pub enum JudgeCommand {
    /// Browse failures, inspect attempts and repair reviews. Redirect output for plain text.
    Diagnose {
        #[arg(long)]
        config: Option<PathBuf>,
        #[arg(long)]
        state_dir: Option<PathBuf>,
    },
    /// Validate judge, LLM and optional email settings without network or database I/O.
    #[command(after_help = worker_help())]
    CheckConfig {
        /// Config file; defaults to MIMIR_CONFIG, then the XDG config path.
        #[arg(long)]
        config: Option<PathBuf>,
    },
    /// Watch for pending reviews. SIGHUP reloads configuration.
    #[command(after_help = worker_help())]
    Watch {
        #[arg(long)]
        config: Option<PathBuf>,
        #[arg(long)]
        state_dir: Option<PathBuf>,
    },
    /// Pause reminders for exact active question keys supplied as a JSON array.
    ReminderHold {
        #[arg(long)]
        input: PathBuf,
        /// Resume the original schedule, including any overdue reminder.
        #[arg(long)]
        release: bool,
        #[arg(long)]
        config: Option<PathBuf>,
        #[arg(long)]
        state_dir: Option<PathBuf>,
    },
    /// Discuss a held case with the judge. Inspect evidence and decide what to remember.
    Repair {
        #[arg(long)]
        config: Option<PathBuf>,
        #[arg(long)]
        state_dir: Option<PathBuf>,
        #[arg(long)]
        experience: uuid::Uuid,
        #[arg(long)]
        revision: i64,
        /// Prepare a new draft from the stored source and ask before saving.
        #[arg(long, conflicts_with = "review")]
        retry: bool,
        /// Submit a complete corrected review JSON file.
        #[arg(long)]
        review: Option<PathBuf>,
    },
    /// See the last recorded watcher state, review counts, and deferred work.
    Status {
        #[arg(long)]
        state_dir: Option<PathBuf>,
        /// Print the existing machine-readable snapshot.
        #[arg(long)]
        json: bool,
    },
    /// Find a failed attempt and print its cause and private diagnostic details.
    Diagnostics {
        #[arg(long)]
        config: Option<PathBuf>,
        #[arg(long)]
        state_dir: Option<PathBuf>,
        /// List retained attempt IDs without model or tool payloads.
        #[arg(long, conflicts_with = "id")]
        list: bool,
        #[arg(long)]
        id: Option<uuid::Uuid>,
        /// Print the complete machine-readable transcript.
        #[arg(long)]
        json: bool,
    },
}

pub async fn dispatch(command: JudgeCommand) -> i32 {
    if !matches!(
        &command,
        JudgeCommand::Repair { .. } | JudgeCommand::Diagnose { .. }
    ) {
        return dispatch_inner(command).await;
    }
    let interrupted = if matches!(&command, JudgeCommand::Repair { .. }) {
        INCOMPLETE
    } else {
        0
    };
    // Install before polling work. The outer race covers startup, model/tool
    // requests and watch sleeps; dropping its work future drops owned children.
    let listeners = (|| {
        use tokio::signal::unix::{signal, SignalKind};
        Ok::<_, std::io::Error>((
            signal(SignalKind::interrupt())?,
            signal(SignalKind::terminate())?,
        ))
    })();
    let (mut interrupt, mut terminate) = match listeners {
        Ok(listeners) => listeners,
        Err(error) => {
            eprintln!("Cannot install judge stop listeners: {error}");
            return UNAVAILABLE;
        }
    };
    tokio::select! {
        biased;
        _ = interrupt.recv() => interrupted,
        _ = terminate.recv() => interrupted,
        code = dispatch_inner(command) => code,
    }
}

async fn dispatch_inner(command: JudgeCommand) -> i32 {
    match command {
        JudgeCommand::Diagnose { config, state_dir } => {
            use std::io::IsTerminal;
            let mut no_current_actions = false;
            if std::io::stdin().is_terminal() && std::io::stdout().is_terminal() {
                match browser::run(config.as_deref(), state_dir.as_deref()).await {
                    Ok(true) => return 0,
                    Ok(false) => no_current_actions=true,
                    Err(e) => eprintln!("Cannot open the interactive case list ({e:#}). Showing the last recorded status."),
                }
            }
            match diagnose::show(config.as_deref(), state_dir.as_deref(), no_current_actions) {
                Ok(()) => 0,
                Err(error) => {
                    eprintln!("Cannot read diagnostic state: {error}");
                    UNAVAILABLE
                }
            }
        }
        JudgeCommand::ReminderHold {
            input,
            release,
            config,
            state_dir,
        } => {
            match notification::hold_questions(
                &input,
                release,
                config.as_deref(),
                state_dir.as_deref(),
            ) {
                Ok(n) => {
                    println!(
                        "{} {n} question reminders",
                        if release { "Released" } else { "Held" }
                    );
                    0
                }
                Err(error) => {
                    eprintln!("Reminder selection failed: {error:#}");
                    INCOMPLETE
                }
            }
        }
        JudgeCommand::CheckConfig { config } => match config::load(config.as_deref()) {
            Ok(_settings) => {
                eprintln!("{CAPACITY_WARNING}");
                println!("{}", json!({"status":"valid","schema_version":1}));
                0
            }
            Err(error) => {
                eprintln!("judge configuration: {error}");
                println!(
                    "{}",
                    json!({"status":"invalid_config","error":error.to_string()})
                );
                INVALID_CONFIG
            }
        },
        JudgeCommand::Watch { config, state_dir } => watcher::run(config, state_dir).await,
        JudgeCommand::Repair {
            config,
            state_dir,
            experience,
            revision,
            retry,
            review,
        } => {
            match repair::run(
                config.as_deref(),
                state_dir.as_deref(),
                experience,
                revision,
                retry,
                None,
                review.as_deref(),
            )
            .await
            {
                Ok(code) => code,
                Err(error) => {
                    eprintln!("Review repair: {error:#}");
                    INCOMPLETE
                }
            }
        }
        JudgeCommand::Status { state_dir, json } => {
            let path = match state::resolve(state_dir.as_deref()) {
                Ok(path) => path,
                Err(error) => {
                    if json {
                        println!(
                            "{}",
                            json!({"status":"invalid_config","reason":"invalid_state_path"})
                        );
                    } else {
                        eprintln!("Invalid judge state directory: {error:#}");
                    }
                    return INVALID_CONFIG;
                }
            };
            match (state::read(&path), state::read_failure(&path)) {
                (Ok(report), Ok(_)) if !json => match diagnose::overview(&path, report.as_ref()) {
                    Ok(()) => 0,
                    Err(error) => {
                        eprintln!("Cannot read judge state: {error:#}");
                        UNAVAILABLE
                    }
                },
                _ if !json => {
                    eprintln!("Cannot read judge state at {}", path.display());
                    UNAVAILABLE
                }
                (Ok(Some(report)), Ok(last_failure)) => {
                    println!(
                        "{}",
                        json!({"status":report.status,"snapshot":true,"report":report,"last_failure":last_failure})
                    );
                    0
                }
                (Ok(None), Ok(last_failure)) => {
                    println!(
                        "{}",
                        json!({"status":"never_run","snapshot":true,"last_failure":last_failure})
                    );
                    0
                }
                _ => {
                    println!(
                        "{}",
                        json!({"status":"unavailable","reason":"state_unavailable"})
                    );
                    UNAVAILABLE
                }
            }
        }
        JudgeCommand::Diagnostics {
            config,
            state_dir,
            list,
            id,
            json,
        } => {
            let path = match state::resolve(state_dir.as_deref()) {
                Ok(path) => path,
                Err(_) => {
                    if json {
                        println!(
                            "{}",
                            json!({"status":"invalid_config","reason":"invalid_state_path"})
                        );
                    } else {
                        eprintln!(
                            "The judge state directory is invalid. Check the --state-dir path."
                        );
                    }
                    return INVALID_CONFIG;
                }
            };
            let selected_config = config.unwrap_or_else(mimir_core::config::Config::config_path);
            let result = (|| {
                let diagnostics = state::read_diagnostics(&path)?;
                if list {
                    let attempts = diagnostics
                        .attempts
                        .iter()
                        .map(|trace| {
                            json!({
                                "id":trace.id,
                                "status":trace.status,
                                "block_reason":trace.block_reason,
                                "started_at":trace.started_at,
                                "finished_at":trace.finished_at,
                                "selected_ids":trace.selected_ids,
                                "events":trace.events.len(),
                                "events_omitted":trace.events_omitted
                            })
                        })
                        .collect::<Vec<_>>();
                    return Ok::<_, anyhow::Error>(
                        json!({"status":"available","attempts":attempts}),
                    );
                }
                let first_failure = if id.is_none() {
                    state::read_failure(&path)?.and_then(|incident| incident.first.diagnostics_id)
                } else {
                    None
                };
                let selected = match id.or(first_failure) {
                    Some(id) => diagnostics.attempts.iter().find(|trace| trace.id == id),
                    None => diagnostics.attempts.last(),
                };
                Ok(selected.map_or_else(
                    || json!({"status":"no_diagnostics", "id":id.or(first_failure)}),
                    |trace| json!({"status":"available","trace":trace}),
                ))
            })();
            match result {
                Ok(value) if list => {
                    let stored = match config::load(Some(&selected_config)) {
                        Ok(settings) => transcript::lookup(&settings.core.database, None, true)
                            .await
                            .ok()
                            .flatten()
                            .ok_or("database_unavailable"),
                        Err(_) => Err("invalid_config"),
                    };
                    let merged = diagnostic_list(value, stored);
                    print_diagnostics(&merged, json, &selected_config, &path);
                    0
                }
                Ok(value) if value["status"] == "no_diagnostics" && !value["id"].is_null() => {
                    let Ok(settings) = config::load(Some(&selected_config)) else {
                        if json {
                            println!(
                                "{}",
                                json!({"status":"invalid_config","reason":"invalid_config"})
                            );
                        } else {
                            eprintln!(
                                "Cannot load the selected configuration for transcript lookup."
                            );
                        }
                        return INVALID_CONFIG;
                    };
                    let key = serde_json::from_value::<uuid::Uuid>(value["id"].clone())
                        .expect("serialized trace ID");
                    match transcript::lookup(&settings.core.database, Some(key), false).await {
                        Ok(trace) => {
                            print_diagnostics(
                                &trace.unwrap_or(value),
                                json,
                                &selected_config,
                                &path,
                            );
                            0
                        }
                        Err(_) => {
                            if json {
                                println!(
                                    "{}",
                                    json!({"status":"unavailable","reason":"database_unavailable"})
                                );
                            } else {
                                eprintln!("Cannot read the selected PostgreSQL transcript.");
                            }
                            UNAVAILABLE
                        }
                    }
                }
                Ok(value) => {
                    print_diagnostics(&value, json, &selected_config, &path);
                    0
                }
                Err(_) => {
                    if json {
                        println!(
                            "{}",
                            json!({"status":"unavailable","reason":"state_unavailable"})
                        );
                    } else {
                        eprintln!("Cannot read the judge state directory. Check that the directory is accessible.");
                    }
                    UNAVAILABLE
                }
            }
        }
    }
}

// JudgeStatusProtocol.mergeAttempts. Database rows arrive newest first.
fn diagnostic_list(
    local: serde_json::Value,
    stored: Result<serde_json::Value, &'static str>,
) -> serde_json::Value {
    let mut output =
        stored.unwrap_or_else(|reason| json!({"status":"partial","reason":reason,"attempts":[]}));
    let rows = output["attempts"]
        .as_array_mut()
        .expect("internal diagnostics summary");
    let mut seen: std::collections::HashSet<_> = rows.iter().map(|row| row["id"].clone()).collect();
    if let Some(legacy) = local["attempts"].as_array() {
        rows.extend(
            legacy
                .iter()
                .rev()
                .filter(|row| seen.insert(row["id"].clone()))
                .cloned(),
        );
    }
    output
}

#[test]
fn legacy_attempts_survive_outages_and_overlap_only_once() {
    let local = json!({"attempts":[{"id":"old"},{"id":"both"},{"id":"recent"}]});
    let combined = diagnostic_list(
        local.clone(),
        Ok(json!({"attempts":[{"id":"both","source_revision":8}]})),
    );
    assert_eq!(
        combined["attempts"],
        json!([{"id":"both","source_revision":8},{"id":"recent"},{"id":"old"}])
    );
    let partial = diagnostic_list(local, Err("database_unavailable"));
    assert_eq!(partial["status"], "partial");
    assert_eq!(partial["attempts"].as_array().unwrap().len(), 3);
}

fn print_diagnostics(
    value: &serde_json::Value,
    raw: bool,
    config: &std::path::Path,
    state_dir: &std::path::Path,
) {
    if raw {
        println!("{value}");
        return;
    }

    if let Some(attempts) = value["attempts"].as_array() {
        if value["status"] == "partial" {
            let cause = if value["reason"] == "invalid_config" {
                "Cannot load the selected configuration."
            } else {
                "Cannot read PostgreSQL transcripts."
            };
            println!("{cause} Only local attempts are shown.");
        } else if attempts.is_empty() {
            println!("No failed-review transcripts are available.");
        }
        for attempt in attempts {
            let id = attempt["id"].as_str().unwrap_or("unknown");
            let selected = attempt["selected_ids"]
                .get(0)
                .and_then(serde_json::Value::as_str);
            let experience = attempt["experience_id"]
                .as_str()
                .or(selected)
                .unwrap_or("unknown");
            let revision = attempt["source_revision"]
                .as_i64()
                .map_or_else(|| "unknown".into(), |revision| revision.to_string());
            let date = attempt["created_at"].as_str().unwrap_or("time unavailable");
            println!("{date} — attempt {id}, experience {experience}, revision {revision}");
        }
        if !attempts.is_empty() {
            println!(
                "Read an attempt: mimir judge diagnostics --id <attempt-id> --config {} --state-dir {}",
                notification::quote(config), notification::quote(state_dir)
            );
        }
        return;
    }

    let trace = &value["trace"];
    if trace.is_null() {
        println!("No matching failed-review transcript. Use mimir judge diagnostics --list to see the saved attempts.");
        return;
    }
    let id = trace["id"].as_str().unwrap_or("unknown");
    let selected = trace["selected_ids"]
        .get(0)
        .and_then(serde_json::Value::as_str);
    let experience = trace["experience_id"]
        .as_str()
        .or(selected)
        .unwrap_or("unknown");
    let revision = trace["source_revision"]
        .as_i64()
        .map_or_else(|| "unknown".into(), |revision| revision.to_string());
    println!("Attempt {id} — experience {experience}, source revision {revision}");
    if let Some(date) = trace["created_at"].as_str() {
        println!("Recorded at {date}.");
    }
    let events = trace["transcript"]["events"]
        .as_array()
        .or_else(|| trace["events"].as_array());
    let terminal_event = events.and_then(|events| {
        events.iter().rev().find(|event| {
            matches!(
                event["kind"].as_str(),
                Some(
                    "tool_rejection"
                        | "tool_parse_rejection"
                        | "tool_error"
                        | "model_error"
                        | "question"
                        | "obstacle"
                        | "host_handoff"
                        | "missing_submission"
                )
            ) || (event["kind"] == "tool_result"
                && matches!(
                    event["detail"]["status"].as_str(),
                    Some("needs_input" | "needs_correction")
                ))
        })
    });
    if let Some(summary) = events.and_then(|events| browser::protocol_failure(events)) {
        println!("{summary}");
    } else if let Some(event) = terminal_event {
        let detail = &event["detail"];
        let reason = detail["reason"]
            .as_str()
            .or_else(|| detail["fault"]["message"].as_str())
            .or_else(|| detail["question"].as_str())
            .or_else(|| detail.as_str());
        match &detail["process"] {
            process
                if ["stdout", "stderr"]
                    .iter()
                    .any(|key| process[key].as_str().is_some_and(window::refused)) =>
            {
                println!("Why it stopped: the backend rejected the review input because it exceeded its size limit.");
            }
            _ => {
                if let Some(reason) = reason {
                    println!("Why it stopped: {reason}");
                } else if event["kind"] == "tool_result" {
                    println!(
                        "The tool returned {} without recording a reason.",
                        detail["status"]
                    );
                } else {
                    println!("The transcript has no recorded failure reason.");
                }
            }
        }
        if let Some(action) = detail["requested_remedy"]
            .as_str()
            .or_else(|| detail["requested_action"].as_str())
        {
            let owner = if detail["recipient"] == "user" {
                "operator"
            } else {
                "judge"
            };
            println!("Requested action ({owner}): {action}");
        }
    } else if events.is_some_and(|events| {
        events.iter().any(|event| {
            matches!(
                event["kind"].as_str(),
                Some("model_done" | "completion_claim")
            )
        }) && !events
            .iter()
            .any(|event| event["kind"] == "tool_request" && event["tool"] == "review_experience")
    }) {
        println!("Why it stopped: the judge declared completion without submitting a review.");
    } else if let Some(reason) = trace["block_reason"].as_str() {
        println!("Why it stopped: {reason}");
    } else {
        println!("The transcript has no recorded failure reason.");
    }
    if let (Ok(id), Some(revision)) = (experience.parse(), trace["source_revision"].as_i64()) {
        println!(
            "Open the current repair: {}",
            notification::repair_command_for(config, state_dir, id, revision)
        );
    }
    if let Some(event) = terminal_event {
        print!("{}", process_diagnostics(&event["detail"]));
    }
    println!("Use --json for the complete private transcript.");
}

// Only explicit diagnostic inspection prints captured streams. Routine logs,
// reports and notifications use the summary stored alongside them.
fn process_diagnostics(detail: &serde_json::Value) -> String {
    let mut text = String::new();
    for (field, heading) in [
        ("stderr", "Failed process error output"),
        ("stdout", "Failed process response"),
    ] {
        if let Some(stream) = detail["process"][field].as_str().filter(|s| !s.is_empty()) {
            text.push_str(heading);
            text.push_str(":\n");
            text.push_str(stream);
            if !stream.ends_with('\n') {
                text.push('\n');
            }
        }
    }
    text
}

#[test]
fn explicit_process_diagnostics_show_complete_streams_without_json_wrappers() {
    let stream = format!("{}\nRecovery instruction at the end", "x".repeat(70000));
    let rendered = process_diagnostics(&serde_json::json!({
        "process": { "stderr": stream, "stdout": "response" }
    }));
    assert!(rendered.contains(&stream));
    assert!(rendered.starts_with("Failed process error output:\n"));
    assert!(rendered.ends_with("Failed process response:\nresponse\n"));
    assert!(process_diagnostics(&serde_json::json!({"reason": "old record"})).is_empty());
}

struct RunOutcome {
    degraded: bool,
    next: recovery::Next,
    database_ready: bool,
    failure_detail: Option<String>,
}

/// Delay until the next occurrence of the local time a provider message
/// declares as its limit reset ("resets 6:50am"). `now_minutes` is the
/// current local time in minutes since midnight. A message without a usable
/// reset leaves the watcher waiting for a configuration edit or SIGHUP.
fn provider_resume_delay(detail: &str, now_minutes: u32) -> Option<u32> {
    let (_, reset) = detail.split_once("resets")?;
    let (hour, rest) = reset.trim_start().split_once(':')?;
    let hour = hour.parse::<u32>().ok()?;
    let minute = rest.get(..2)?.parse::<u32>().ok()?;
    let suffix = rest.get(2..)?.trim_start().get(..2)?;
    if !(1..=12).contains(&hour) || minute >= 60 {
        return None;
    }
    let is_pm = suffix.eq_ignore_ascii_case("pm");
    if !is_pm && !suffix.eq_ignore_ascii_case("am") {
        return None;
    }
    let target = ((hour % 12) + if is_pm { 12 } else { 0 }) * 60 + minute;
    let delta = (target + 1440 - now_minutes) % 1440;
    Some(if delta == 0 { 1440 } else { delta })
}

fn record_startup_failure(
    config: Option<&std::path::Path>,
    state_dir: Option<&std::path::Path>,
    reason: &str,
    error: &anyhow::Error,
    phase: Option<&str>,
) {
    let Ok(path) = state::resolve(state_dir) else {
        return;
    };
    let Ok(Some(state)) = state::State::lock(path) else {
        return;
    };
    let mut report = state::Report::new("blocked", 0, 0, 0, 0, 0);
    report.block_reason = Some(reason.into());
    report.failure_detail = Some(format!("{error:#}"));
    report.preserve_deferrals(state.path());
    report.stamp();
    if reason != "database_unavailable" {
        if let Err(error) = notification::startup_failure(config, &state, &mut report) {
            report.notification = "unavailable".into();
            eprintln!("Cannot enqueue the startup failure email: {error:#}");
        }
    }
    let _ = state.record_incident(&report);
    let _ = state.write(&report);
    if let Some(phase) = phase {
        let _ = state.write_runtime(&json!({"version":env!("CARGO_PKG_VERSION"),"pid":std::process::id(),"phase":phase,"needs_attention":true}));
    }
}

struct HostedBatch<'a> {
    subscription: &'a mut mimir_core::db::WorkSubscription,
    requests: &'a mut tokio::sync::mpsc::Receiver<mailbox::RequestHandle>,
    initial: Option<mailbox::RequestHandle>,
    incarnation: uuid::Uuid,
    watch_controls: Option<watcher::WatchControls<'a>>,
}

async fn run_once(
    settings: config::RuntimeConfig,
    path: PathBuf,
    session: &mut recovery::Session,
    hosted: HostedBatch<'_>,
) -> RunOutcome {
    session.select_scope(&settings);
    let state = match state::State::owned(path.clone()) {
        Ok(state) => state,
        Err(error) => {
            let action = format!(
                "Restore ownership and private read/write access to {}. {error:#}",
                path.display()
            );
            if let Err(mail_error) = notification::shared_action(
                Some(&settings.path),
                &path,
                "state_unavailable",
                &action,
            ) {
                eprintln!("{action} The alert outbox is also unavailable: {mail_error:#}");
            }
            return RunOutcome {
                degraded: true,
                database_ready: false,
                failure_detail: None,
                next: recovery::Next::Correct {
                    code: "state_unavailable",
                    action,
                },
            };
        }
    };
    let _=state.write_runtime(&json!({"version":env!("CARGO_PKG_VERSION"),"pid":std::process::id(),"phase":"reviewing","config_format":settings.operations.config_version}));
    let settings = std::sync::Arc::new(settings);
    let state = std::sync::Arc::new(state);
    let (report, next) = match parallel::run(settings.clone(), state.clone(), session, hosted).await
    {
        Ok(result) => result,
        Err(error) => {
            let mut report = state::Report::new("blocked", 0, 0, 0, 0, 0);
            report.block_reason = Some("mcp_or_configuration_error".into());
            report.failure_detail = Some(format!("{error:#}"));
            report.capture_source(&error);
            let next = if watcher::temporary_database_failure(&error) {
                recovery::Next::Reconnect
            } else {
                recovery::Next::Correct {
                    code: "tool_client",
                    action: format!(
                        "Restore the judge service and request another scan. {error:#}"
                    ),
                }
            };
            (
                runner::finish_report(&settings, &state, report, true, &next).await,
                next,
            )
        }
    };
    if report.status != "idle" && !matches!(&next, recovery::Next::Reconnect) {
        let logging = &settings.operations.logging;
        if let Err(error) = logging.prepare().and_then(|()| {
            logging.event(
                "judge",
                &format!(
                    "batch {}; confirmed={}; pending={}; unavailable={}; reason={}",
                    report.status,
                    report.confirmed,
                    report.pending,
                    report.unavailable,
                    report.block_reason.as_deref().unwrap_or("none")
                ),
            )
        }) {
            eprintln!("Cannot save the batch outcome to the operational log: {error:#}");
        }
    }
    let _=state.write_runtime(&json!({"version":env!("CARGO_PKG_VERSION"),"pid":std::process::id(),"phase":"batch_finished","outcome":report.status,"config_format":settings.operations.config_version}));
    RunOutcome {
        degraded: report.operator_needed.unwrap_or(false),
        database_ready: report.database_cases && !matches!(&next, recovery::Next::Reconnect),
        failure_detail: report.failure_detail.clone(),
        next,
    }
}

#[cfg(test)]
fn observed(project: &str, problem: &str) -> mimir_core::learning::Experience<()> {
    use mimir_core::learning::Outcome;
    use mimir_core::proposal::{Evidence, Proposal};
    Proposal {
        project: project.into(),
        problem: problem.into(),
        conditions: vec![format!("isolated run {}", uuid::Uuid::new_v4())],
        decision: "inspect the stored result".into(),
        reasoning: "verify a durable change".into(),
        expectation: "one published result".into(),
        observation: "one result found".into(),
        outcome: Outcome::Success,
        lesson: "read back after publication".into(),
        applicability: "isolated watcher checks".into(),
        evidence: vec![Evidence::Verification {
            property: "stored result count".into(),
            method: "query".into(),
            expected: "1".into(),
            actual: "1".into(),
        }],
        belief_ids: vec![],
        pattern_id: None,
    }
    .into_experience(())
    .unwrap()
}

#[cfg(test)]
mod watch_tests {
    use super::*;
    use std::os::unix::fs::OpenOptionsExt;

    #[test]
    fn provider_reset_delay_targets_the_declared_local_time() {
        let message = "You've hit your 5-hour limit · resets 6:50am (America/Los_Angeles)";
        assert_eq!(provider_resume_delay(message, 120), Some(290));
        assert_eq!(provider_resume_delay(message, 420), Some(1430));
        assert_eq!(provider_resume_delay(message, 410), Some(1440));
    }

    #[test]
    fn provider_reset_delay_handles_pm_and_unparseable_messages() {
        assert_eq!(provider_resume_delay("resets 11:30pm", 0), Some(1410));
        for message in [
            "some unrelated failure",
            "resets 6:",
            "resets 6:é",
            "resets 6:99am",
            "resets 13:20pm",
            "resets 6:50",
        ] {
            assert_eq!(provider_resume_delay(message, 0), None);
        }
    }

    #[test]
    fn invalid_configuration_replaces_stale_status_and_preserves_incident() {
        let dir =
            std::env::temp_dir().join(format!("mimir-judge-config-test-{}", uuid::Uuid::new_v4()));
        std::fs::create_dir(&dir).unwrap();
        let config = dir.join("invalid.toml");
        std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&config)
            .unwrap();
        let state_dir = dir.join("state");
        let state = state::State::lock(state_dir.clone()).unwrap().unwrap();
        state
            .write(&state::Report::new("idle", 0, 0, 0, 0, 0))
            .unwrap();
        drop(state);
        let error = config::load(Some(&config))
            .err()
            .expect("invalid configuration");
        record_startup_failure(
            Some(&config),
            Some(&state_dir),
            "invalid_config",
            &error,
            None,
        );
        let report = state::read(&state_dir).unwrap().unwrap();
        assert_eq!(report.status, "blocked");
        assert_eq!(report.block_reason.as_deref(), Some("invalid_config"));
        let incident = state::read_failure(&state_dir).unwrap().unwrap();
        assert_eq!(
            incident.first.block_reason.as_deref(),
            Some("invalid_config")
        );
        std::fs::remove_dir_all(dir).unwrap();
    }
}
