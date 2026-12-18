//! Human-readable projections of the recorded watcher and review state.
use super::{
    config,
    lifecycle::Phase,
    notification,
    state::{self, RepairCase, Report},
};
use serde_json::Value;
use std::path::Path;

fn classified(report: &Report) -> Option<&str> {
    if report
        .failure_source
        .as_ref()
        .is_some_and(|source| source.stage == "quotation_mismatch")
    {
        Some("quotation_mismatch")
    } else {
        report.block_reason.as_deref()
    }
}

fn cause(code: Option<&str>) -> &'static str {
    match code {
        None => "No batch failure recorded.",
        Some("quotation_mismatch") => "A proposed quotation did not match its cited source.",
        Some("invalid_config") => "The configuration is incompatible or incomplete.",
        Some("database_unavailable") => "The watcher could not connect to PostgreSQL.",
        Some("database_setup") => {
            "The watcher could not subscribe to PostgreSQL work notifications."
        }
        Some("backend_timeout") => "The model did not finish within the configured deadline.",
        Some("model_budget_exhausted") => {
            "The attempt exhausted the configured model request budget."
        }
        Some("backend_error" | "mcp_or_configuration_error") => {
            "The review backend or its tool connection failed."
        }
        Some("tool_error") => "A review tool failed. Check the stored outcome before retrying.",
        Some("invalid_judge_reply") => "The model returned an invalid reply twice. Mimir discarded it and left the source pending.",
        Some("no_submission") => "The judge stopped without submitting a review.",
        Some("provider_usage_limit") => "The provider has paused model requests.",
        Some(
            "review_deferred" | "review_needs_answer" | "needs_input" | "review_requires_repair",
        ) => "One or more reviews have an open repair case.",
        Some("review_source_changed") => "The experience changed during review.",
        Some("revision_not_confirmed") => {
            "PostgreSQL has not confirmed a review for the selected revision."
        }
        Some(_) => "The batch could not complete.",
    }
}

pub(super) fn action_for_case(case: &RepairCase) -> (&'static str, &'static str) {
    match case.phase() {
        Phase::Retry | Phase::Release => ("Judge", "No answer is needed. Select Retry from original evidence in judge diagnose and inspect the draft before saving."),
        Phase::Draft => ("You", "Open the saved answer to prepare and approve a draft."),
        Phase::Question | Phase::Followup => ("You", "Open the repair to read and answer the question."),
        Phase::Edit => ("Judge", "Open the repair to see the judge's proposed review before deciding whether to save it."),
        Phase::Backend => ("You", "Open the repair to verify or change the backend."),
        Phase::Client => ("You", "Restore the review tool, then verify it in repair."),
        Phase::Access => ("You", "Restore database read access, then verify it in repair."),
        Phase::InspectOnly => ("You", "Inspect the evidence and supply a corrected review."),
        Phase::Automatic => ("Judge", "The watcher can resume this review."),
        Phase::Discard | Phase::Closed => ("Judge", "No action is required."),
    }
}

fn default_action(code: Option<&str>) -> (&'static str, &'static str) {
    match code {
        Some("invalid_judge_reply") => ("Mimir", INVALID_RETRY),
        Some("invalid_config") => (
            "You",
            "Run mimir judge check-config and correct the reported setting.",
        ),
        Some("database_unavailable") => (
            "Watcher",
            "The watcher retries automatically. Check PostgreSQL if the outage persists.",
        ),
        Some("database_setup") => (
            "You",
            "Correct the database setup, then reload the watcher.",
        ),
        Some("provider_usage_limit") => (
            "Watcher",
            "The watcher resumes when the provider limit resets.",
        ),
        Some(
            "review_deferred" | "review_needs_answer" | "needs_input" | "review_requires_repair",
        ) => (
            "You",
            "Open the affected repair case to see its next action.",
        ),
        Some("review_source_changed") => {
            ("Watcher", "The watcher checks the current source revision.")
        }
        Some(_) => ("You", "Inspect the attempt with mimir judge diagnostics."),
        None => (
            "Watcher",
            "The watcher picks up eligible work automatically.",
        ),
    }
}

pub fn summary(report: Option<&Report>) -> String {
    let Some(report) = report else {
        return "No recorded batch. Use mimir judge diagnose to inspect the local watcher state.\n"
            .into();
    };
    let code = classified(report);
    let (owner, default) = default_action(code);
    let mut text = format!(
        "Cause: {}\nBatch impact: {} confirmed, {} pending, {} unavailable.\nNext action ({owner}): {default}\n",
        cause(code), report.confirmed, report.pending, report.unavailable
    );
    if let Some(action) = &report.recovery_action {
        text.push_str(&format!("Watcher plan: {action}\n"));
    }
    text
}

fn local_time(seconds: u64) -> String {
    i64::try_from(seconds)
        .ok()
        .filter(|&seconds| seconds > 0)
        .and_then(|seconds| chrono::DateTime::from_timestamp(seconds, 0))
        .map(|time| {
            time.with_timezone(&chrono::Local)
                .format("%Y-%m-%d %H:%M:%S %:z")
                .to_string()
        })
        .unwrap_or_else(|| "time unavailable".into())
}

fn watcher_snapshot(runtime: Option<&Value>) {
    let Some(runtime) = runtime else {
        println!("Watcher: no recorded state.");
        return;
    };
    let phase = match runtime["phase"].as_str() {
        Some("reviewing") => "reviewing",
        Some("waiting_for_work") => "waiting for work",
        Some("waiting_for_provider") => "waiting for the provider",
        Some("reconnecting_database") => "reconnecting to PostgreSQL",
        Some("awaiting_repair") => "waiting for repair",
        Some("batch_finished") => "batch finished",
        Some("reloading_configuration") => "reloading configuration",
        _ => "unknown phase",
    };
    println!(
        "Last recorded watcher state: {} (PID {}, Mimir {}).",
        phase,
        runtime["pid"],
        runtime["version"].as_str().unwrap_or("unknown")
    );
    if let Some(seconds) = runtime["next_attempt_unix"].as_u64() {
        println!("Next recorded retry: {}", local_time(seconds));
    }
}

pub(super) fn overview(path: &Path, report: Option<&Report>) -> anyhow::Result<()> {
    let runtime = state::read_runtime(path).unwrap_or_else(|_| {
        eprintln!("Watcher details unavailable.");
        None
    });
    watcher_snapshot(runtime.as_ref());
    if let Some(report) = report {
        println!(
            "Last batch at {}: {} confirmed, {} pending, {} unavailable, {} source revisions changed.",
            local_time(report.recorded_at), report.confirmed, report.pending, report.unavailable, report.corrected
        );
        println!(
            "Deferred reviews in this snapshot: {}.",
            report.deferred_reviews.len()
        );
        if classified(report).is_some() {
            println!("{}", cause(classified(report)));
        }
    } else {
        println!("No batch report has been recorded.");
    }
    println!(
        "Explain this state: mimir judge diagnose --state-dir {}",
        notification::quote(path)
    );
    Ok(())
}

pub fn show(
    config_path: Option<&Path>,
    state_dir: Option<&Path>,
    no_current_actions: bool,
) -> anyhow::Result<()> {
    let selected = config_path
        .map(Path::to_path_buf)
        .unwrap_or_else(mimir_core::config::Config::config_path);
    let path = state::resolve(state_dir)?;
    let report = state::read(&path)?;
    println!("Judge diagnostics on this computer");
    println!("Config: {}", selected.display());
    println!("State: {}", path.display());
    match config::load(Some(&selected)) {
        Ok(_) => println!("Configuration: valid."),
        Err(error) => println!("Configuration needs attention: {error}"),
    }
    let runtime = state::read_runtime(&path)?;
    watcher_snapshot(runtime.as_ref());
    // A current empty browser result supersedes old review instructions.
    if no_current_actions {
        println!("No reviews currently need your action.");
    }
    let stale_advice = no_current_actions
        && report.as_ref().is_some_and(|r| {
            matches!(
                classified(r),
                Some(
                    "review_deferred"
                        | "review_needs_answer"
                        | "needs_input"
                        | "review_requires_repair"
                )
            )
        });
    if !stale_advice {
        print!("{}", summary(report.as_ref()));
    }
    if let Some(report) = report {
        println!("Last batch recorded at {}.", local_time(report.recorded_at));
        for held in report
            .deferred_reviews
            .iter()
            .filter(|_| !no_current_actions)
        {
            let (owner, action) = held.repair.as_ref().map_or(
                ("You", "Open the repair to inspect the held review."),
                action_for_case,
            );
            println!(
                "Experience {}, revision {} ({owner}): {action}",
                held.id, held.revision
            );
            println!(
                "  {}",
                notification::repair_command_for(&selected, &path, held.id, held.revision)
            );
        }
        if let Some(id) = report.diagnostics_id {
            println!(
                "Private attempt details: {}",
                notification::diagnostic_command(&selected, &path, id)
            );
        }
    }
    Ok(())
}

pub(super) const INVALID_RETRY: &str = "No answer is required. Correct the source or send SIGHUP to the watcher to retry all excluded revisions. Unrelated work leaves them excluded.";

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn actionable_public_summary_excludes_private_payload() {
        let mut report = Report::new("blocked", 1, 0, 0, 1, 0);
        report.block_reason = Some("backend_timeout".into());
        report.recovery_action = Some("A retry is scheduled.".into());
        report.failure_detail = Some("PRIVATE_CREDENTIAL".into());
        report.failure_source = Some(state::SourceFailure::input(
            "quotation_mismatch",
            b"PRIVATE_SOURCE",
            "PRIVATE_DETAIL",
        ));
        let text = summary(Some(&report));
        assert!(text.contains("quotation"));
        assert!(text.contains("1 pending"));
        assert!(text.contains("A retry is scheduled."));
        assert!(!text.contains("PRIVATE"));
    }
}
