#[cfg(test)]
use super::recovery::Session;
use super::{
    attempt_control::{Control, Superseded},
    cases,
    config::RuntimeConfig,
    lifecycle::{self, Mail, Phase, Scan},
    mailbox::{PreparedReview, Reply},
    mcp::{CandidateConflict, Client, McpApplicationError, UndeclaredBeliefCandidate},
    notification,
    recovery::{Entry, Next, Obstacle, Preparation, Resolution, Task},
    repair,
    state::{
        self, DeferredReview, FailureDiagnostic, Remedy, RepairCase, Report, SourceFailure, State,
    },
    PREPARE_REVIEW_TOOL,
};
use anyhow::{anyhow, bail, ensure, Context, Result};
use chrono::Timelike;
use mimir_core::judge_coordination::PublicationReply;
use mimir_core::learning::{ExperienceState, Review};
use mimir_core::validation::{Code, Refusal, RefusalKind, Segment};
use serde_json::{json, Value};
use std::future::Future;
use std::pin::Pin;
use uuid::Uuid;

pub enum Action {
    Review {
        rationale: String,
        changes: Value,
    },
    Tool {
        name: String,
        arguments: Value,
    },
    RejectedTool {
        name: String,
        source: SourceFailure,
    },
    CompletionClaim {
        explanation: String,
    },
    Question {
        need: Option<super::interaction::Need>,
        recipient: super::interaction::Audience,
        question: String,
        context: String,
    },
    RejectedMessage {
        source: SourceFailure,
    },
}

#[derive(Debug)]
struct InputRejected(String);

impl std::fmt::Display for InputRejected {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for InputRejected {}

macro_rules! input_ensure {
    ($condition:expr, $message:literal) => {
        if !$condition {
            return Err(InputRejected($message.into()).into());
        }
    };
}

/// Backends request operations; only the host owns the MCP client and scope.
pub trait Backend {
    /// Begin from the pinned source, never from an interrupted conversation.
    fn restart(&mut self);
    fn has_pending(&self) -> bool;
    fn ownership_checks(&self, _first: &Action) -> Vec<Ownership> {
        Vec::new()
    }
    fn owns_process(&self) -> bool {
        false
    }
    fn next<'a>(
        &'a mut self,
        selected: &'a ExperienceState,
        last: Option<&'a Value>,
        tools: &'a [Value],
    ) -> Pin<Box<dyn Future<Output = Result<Action>> + Send + 'a>>;
}

pub struct Ownership {
    index: usize,
    id: String,
    global_allowed: bool,
}

pub(super) fn ownership(index: usize, action: &Action) -> Option<Ownership> {
    let Action::Tool { name, arguments } = action else {
        return None;
    };
    if !matches!(
        name.as_str(),
        "get_belief" | "explain_belief" | "query_intervention"
    ) {
        return None;
    }
    Some(Ownership {
        index,
        id: arguments["id"].as_str()?.into(),
        global_allowed: name == "get_belief",
    })
}

async fn check_ownership(
    client: &mut Client,
    selected: &ExperienceState,
    checks: Vec<Ownership>,
) -> Result<()> {
    for check in checks {
        let source = client.tool("get_belief", json!({"id":check.id})).await?;
        ensure!(
            source.get("status").is_none(),
            "Unable to verify evidence ownership. Check the evidence service."
        );
        if source["project"] != selected.experience.project
            && !(check.global_allowed && source.get("project").is_some_and(Value::is_null))
        {
            let path = if check.index == 0 {
                "message".to_owned()
            } else {
                format!("following_messages[{}]", check.index - 1)
            };
            return Err(Refusal::invalid(Code::WrongIdentity, vec![Segment::Key("id".into())],
                format!("{path}.arguments_json.id: use a belief from the selected project. Global beliefs can only be read with get_belief.")).into());
        }
    }
    Ok(())
}

/// Missing adapters enter the normal backend recovery path.
pub struct UnavailableBackend;
impl Backend for UnavailableBackend {
    fn restart(&mut self) {}
    fn has_pending(&self) -> bool {
        false
    }
    fn next<'a>(
        &'a mut self,
        _selected: &'a ExperienceState,
        _last: Option<&'a Value>,
        _tools: &'a [Value],
    ) -> Pin<Box<dyn Future<Output = Result<Action>> + Send + 'a>> {
        Box::pin(async { bail!("configured backend adapter is not installed") })
    }
}

pub(super) fn parse_state(value: Value) -> Result<ExperienceState> {
    serde_json::from_value(value.clone()).map_err(|error| {
        state::SourceFailure::json(
            "invalid experience state",
            value.to_string().as_bytes(),
            error,
        )
        .into()
    })
}

fn still_deferred(deferred: &DeferredReview, revision: i64, reviewed_revision: i64) -> bool {
    revision == deferred.revision && reviewed_revision < revision
}

fn project_for(selected: &ExperienceState) -> &str {
    &selected.experience.project
}

async fn visible_belief(client: &mut Client, id: &str, project: &str) -> Result<bool> {
    let _: Uuid = id
        .parse()
        .map_err(|_| InputRejected("invalid belief id".into()))?;
    let belief = client.tool("get_belief", json!({"id":id})).await?;
    Ok(!belief.is_null()
        && (belief["project"] == project || belief.get("project").is_some_and(Value::is_null)))
}

pub(super) fn model_review(
    selected: &ExperienceState,
    args: &Value,
    reviewer: &str,
) -> Result<Review> {
    input_ensure!(
        args["expected_review_revision"].as_i64() == Some(selected.review_revision),
        "stale review token"
    );
    mimir_core::json_input::require_named_records("review", &args["review"])?;
    let mut review: Review = serde_json::from_value(args["review"].clone()).map_err(|error| {
        state::SourceFailure::json(
            "invalid review arguments",
            args["review"].to_string().as_bytes(),
            error,
        )
    })?;
    input_ensure!(
        review.experience_id == selected.experience.id
            && review.experience_revision == selected.revision,
        "review is outside pinned revision"
    );
    review.reviewer = reviewer.into();
    review.validate().map_err(|error| {
        if error.is::<Refusal>() {
            return error;
        }
        InputRejected(format!(
            "{error}. {}",
            super::evidence::guidance(&selected.experience)
        ))
        .into()
    })?;
    review.validate_recorded_evidence(&selected.experience)?;
    Ok(review)
}

async fn scoped_tool(
    client: &mut Client,
    selected: &ExperienceState,
    name: &str,
    mut args: Value,
    control: Option<&mut Control>,
) -> Result<Value> {
    input_ensure!(args.is_object(), "tool arguments must be an object");
    let project = project_for(selected);
    let id = selected.experience.id.to_string();
    match name {
        "get_lesson_assessment" | "lesson_assessment_history" => {
            input_ensure!(
                args["project"] == project,
                "assessment is outside selected project"
            );
            if name == "lesson_assessment_history" {
                let limit = args["limit"].as_u64().unwrap_or(20);
                input_ensure!(limit > 0, "history limit must be positive");
            }
        }
        "get_experience" | "experience_history" | "get_learning_review" => {
            input_ensure!(args["id"] == id, "experience is outside pinned batch");
            if name == "experience_history" {
                let current = client.tool("get_experience", json!({"id":id})).await?;
                let state = parse_state(current)?;
                ensure!(
                    state.experience.project == project
                        && state.experience.id == selected.experience.id
                        && state.revision == selected.revision
                        && state.review_revision == selected.review_revision,
                    "History no longer matches the selected experience, project or revision"
                );
            }
        }
        "review_experience" => {
            // Source validation needs PostgreSQL-assigned item IDs and resolved
            // assessment keys. The service performs it after allocation, inside
            // the review transaction; the judge forwards the raw keyed input.
            let checked = model_review(selected, &args, "mimir-judge")?;
            args["review"]["reviewer"] = json!(checked.reviewer);
        }
        "query_relevant" | "query_learning_context" | "query_document" | "get_contradictions" => {
            input_ensure!(
                args["project"] == project,
                "query is outside selected project"
            );
            if name != "get_contradictions" && args.get("limit").is_some() {
                input_ensure!(
                    args["limit"].as_u64().is_some_and(|limit| limit > 0),
                    "query limit must be positive when supplied; judge searches return at most five per result group"
                );
            }
        }
        "get_belief" | "explain_belief" | "query_intervention" => {
            let belief_id = args["id"]
                .as_str()
                .ok_or_else(|| InputRejected("missing belief id".into()))?;
            // Provenance lookup is host-only and not counted as a model tool attempt.
            let _: Uuid = belief_id
                .parse()
                .map_err(|_| InputRejected("invalid belief id".into()))?;
            let source = client.tool("get_belief", json!({"id":belief_id})).await?;
            if name == "get_belief" {
                input_ensure!(
                    !source.is_null()
                        && (source["project"] == project
                            || source.get("project").is_some_and(Value::is_null)),
                    "belief is outside selected project"
                );
                return Ok(source);
            }
            if source["project"] != project {
                return Err(Refusal::invalid(
                    Code::WrongIdentity,
                    vec![Segment::Key("id".into())],
                    format!("Use a belief from the selected project for explanations or interventions. Belief {belief_id} cannot be used here. Global beliefs can be read with get_belief."),
                ).into());
            }
            if name == "explain_belief" {
                input_ensure!(
                    args.get("limit").is_none_or(|value| value.as_u64().is_some_and(|n| n > 0)),
                    "explain_belief limit must be a positive integer when supplied. Omit limit to request all matching reviews."
                );
                input_ensure!(
                    args.get("offset").is_none_or(|value| value.as_u64().is_some()),
                    "explain_belief offset must be a nonnegative integer when supplied. Omit offset to start at the beginning."
                );
            }
            if name == "query_intervention" {
                input_ensure!(
                    args["value"]
                        .as_f64()
                        .is_some_and(|n| (0.0..=1.0).contains(&n)),
                    "invalid intervention value"
                );
            }
        }
        _ => return Err(InputRejected("tool is not allowed for judge".into()).into()),
    }
    let result = match control.filter(|_| name == "review_experience") {
        Some(control) => {
            let submission = control.submit().await?;
            let result = client.tool(name, args).await;
            let refusal = match &result {
                Ok(reply) if reply["status"] == "needs_correction" => {
                    serde_json::from_value(reply["fault"].clone()).ok()
                }
                Err(error) => error
                    .downcast_ref::<McpApplicationError>()
                    .map(|error| error.0.clone())
                    .or_else(|| {
                        error
                            .downcast_ref::<CandidateConflict>()
                            .map(|error| error.0.clone())
                    })
                    .or_else(|| {
                        error
                            .downcast_ref::<UndeclaredBeliefCandidate>()
                            .map(|error| error.0.clone())
                    }),
                _ => None,
            };
            if let Some(fault) = refusal {
                control
                    .reply(submission, PublicationReply::RefusedWithoutWrite(fault))
                    .await?;
            } else if result
                .as_ref()
                .is_ok_and(|reply| reply["status"] == "needs_correction")
            {
                bail!("submission refusal did not contain a typed fault; read back the review");
            }
            result
        }
        None => client.tool(name, args).await,
    };
    let mut value = result?;
    if matches!(
        value["status"].as_str(),
        Some("needs_input" | "needs_correction")
    ) {
        return Ok(value);
    }
    if name == "get_experience" {
        let state = parse_state(value.clone())?;
        ensure!(
            state.experience.project == project
                && state.experience.id == selected.experience.id
                && state.revision == selected.revision
                && state.review_revision == selected.review_revision,
            "MCP returned out-of-scope experience"
        );
    }
    match name {
        "query_relevant" => {
            // Current servers return the retrieval report (context, beliefs,
            // semantic_search); a bare array is accepted from older servers.
            let beliefs = if value.is_array() {
                value.as_array().unwrap()
            } else {
                value["beliefs"]
                    .as_array()
                    .ok_or_else(|| anyhow!("invalid belief search result"))?
            };
            ensure!(
                beliefs.iter().all(
                    |b| b["project"] == project || b.get("project").is_some_and(Value::is_null)
                ),
                "MCP returned out-of-scope beliefs"
            );
        }
        "query_learning_context" => {
            let beliefs = value["beliefs"]
                .as_array()
                .ok_or_else(|| anyhow!("invalid learning context"))?;
            let patterns = value["patterns"]
                .as_array()
                .ok_or_else(|| anyhow!("invalid learning context"))?;
            ensure!(
                beliefs.iter().all(
                    |b| b["project"] == project || b.get("project").is_some_and(Value::is_null)
                ) && patterns.iter().all(|p| p["pattern"]["project"] == project
                    || p["pattern"].get("project").is_some_and(Value::is_null)),
                "MCP returned out-of-scope learning context"
            );
        }
        "explain_belief" => {
            let edges = value["incoming_edges"]
                .as_array()
                .ok_or_else(|| anyhow!("invalid explanation"))?;
            let mut filtered = Vec::new();
            for edge in edges {
                let source = edge["from_id"]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid explanation edge"))?;
                if visible_belief(client, source, project).await? {
                    filtered.push(edge.clone());
                }
            }
            value["incoming_edges"] = json!(filtered);
        }
        "query_intervention" => {
            let rows = value
                .as_array()
                .ok_or_else(|| anyhow!("invalid intervention result"))?;
            for row in rows {
                let target = row["id"]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid intervention target"))?;
                ensure!(
                    visible_belief(client, target, project).await?,
                    "intervention crosses selected project"
                );
            }
        }
        "get_contradictions" => {
            let pairs = value
                .as_array()
                .ok_or_else(|| anyhow!("invalid contradiction result"))?;
            let mut filtered = Vec::new();
            for pair in pairs {
                let pair = pair
                    .as_array()
                    .ok_or_else(|| anyhow!("invalid contradiction pair"))?;
                ensure!(pair.len() == 2, "invalid contradiction pair");
                let a = pair[0]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid contradiction ID"))?;
                let b = pair[1]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid contradiction ID"))?;
                if visible_belief(client, a, project).await?
                    && visible_belief(client, b, project).await?
                {
                    filtered.push(json!([a, b]));
                }
            }
            value = json!(filtered);
        }
        _ => {}
    }
    Ok(value)
}

pub(super) async fn observe(
    client: &mut Client,
    selected: &ExperienceState,
) -> Result<&'static str> {
    let value = client
        .tool("get_experience", json!({"id":selected.experience.id}))
        .await?;
    if value.is_null() {
        return Ok("unavailable");
    }
    let state = parse_state(value)?;
    ensure!(
        state.experience.id == selected.experience.id
            && state.experience.project == selected.experience.project,
        "completion read returned an out-of-scope experience"
    );
    if state.revision != selected.revision {
        return Ok("corrected");
    }
    if state.reviewed_revision == selected.revision
        && state.review_revision > selected.review_revision
    {
        Ok("confirmed")
    } else {
        Ok("pending")
    }
}

#[cfg(test)]
pub async fn run<B: Backend>(settings: &RuntimeConfig, state: &State, backend: &mut B) -> Report {
    run_batch(
        settings,
        state,
        backend,
        None,
        &mut Session::default(),
        cases::Storage::Fixture,
    )
    .await
    .0
}

#[cfg(test)]
async fn run_batch<B: Backend>(
    settings: &RuntimeConfig,
    state: &State,
    backend: &mut B,
    target: Option<ExperienceState>,
    session: &mut Session,
    storage: cases::Storage,
) -> (Report, Next) {
    let mut report = Report::new("blocked", 0, 0, 0, 0, 0);
    let notify = target.is_none();
    let mut attempts = std::collections::HashMap::new();
    let original = session.ready.front().cloned();
    let result = run_inner(
        settings,
        state,
        backend,
        &mut report,
        target,
        &mut attempts,
        &mut session.ready,
        storage,
        None,
        None,
    )
    .await;
    let next = match result {
        Ok(next) => next,
        Err(error) => {
            if let Some(original) = original {
                if session.ready.front().is_none_or(|entry| {
                    entry.id != original.id || entry.revision != original.revision
                }) {
                    session.ready.push_front(original);
                }
            }
            report.block_reason = Some("mcp_or_configuration_error".into());
            report.failure_detail = Some(format!("{error:#}"));
            report.capture_source(&error);
            if report.selected == 0 {
                report.preserve_deferrals(state.path());
            }
            if error.is::<cases::Access>() && super::watcher::temporary_database_failure(&error) {
                Next::Reconnect
            } else if error.is::<cases::Access>() {
                Next::Correct {
                    code: "database_setup",
                    action: format!(
                        "Restore database access to the judge repair records. {error:#}"
                    ),
                }
            } else {
                Next::Correct { code: "tool_client", action: "Restore the program selected by [judge].mcp_command and its database access. After restoring it, reload the watcher to check the connection.".into() }
            }
        }
    };
    session
        .transcripts
        .extend(&settings.core.database, attempts.into_values());
    session
        .transcripts
        .flush(&settings.core.database, &mut report)
        .await;
    (
        finish_report(settings, state, report, notify, &next).await,
        next,
    )
}

pub(super) async fn finish_report(
    settings: &RuntimeConfig,
    state: &State,
    mut report: Report,
    notify: bool,
    next: &Next,
) -> Report {
    report.operator_needed =
        Some(matches!(next, Next::Correct { .. }) || !report.deferred_reviews.is_empty());
    report.recovery_action = Some(match next {
        _ if report.block_reason.as_deref() == Some("invalid_judge_reply") => {
            super::diagnose::INVALID_RETRY.into()
        }
        Next::Scan if report.pending > 0 && report.deferred_reviews.is_empty() => {
            "The watcher will check the source again after the other ready reviews.".into()
        }
        Next::Scan => "The watcher continues with the next eligible review.".into(),
        Next::Reload => "The watcher will reload configuration and reread pending work.".into(),
        Next::WorkEvent => "The watcher is subscribed to new or changed work.".into(),
        Next::Reconnect => {
            "The watcher will reconnect to PostgreSQL and read the queue again.".into()
        }
        Next::Provider(wait) => {
            format!("The provider requested a wait of {wait:?}. The watcher resumes automatically.")
        }
        Next::Correct { action, .. } => action.clone(),
    });
    report.stamp();
    if let Err(error) = state.record_incident(&report) {
        eprintln!("Cannot save the failure incident; review result is unchanged: {error:#}");
    }
    if let Err(error) = state.write(&report) {
        eprintln!("Cannot save the local review report: {error:#}");
    }
    if notify && notification::enqueue_batch(settings, state, &mut report, next).is_err() {
        report.notification = "unavailable".into();
    }
    if let Err(error) = state.write(&report) {
        eprintln!("Cannot save the local review report: {error:#}");
    }
    report
}

pub(super) async fn close_confirmed(
    settings: &RuntimeConfig,
    state: &State,
    db: &tokio_postgres::Client,
    held: &DeferredReview,
) -> Result<()> {
    state.confirm_review(held.id, held.revision)?;
    notification::review_recovered(settings, state.path(), held)?;
    cases::close(db, held).await.context(cases::Access)
}

pub(super) async fn load_deferrals(
    settings: &RuntimeConfig,
    state: &State,
    client: &mut Client,
    db: Option<&tokio_postgres::Client>,
    report: &mut Report,
) -> Result<()> {
    let previous = state::read(state.path()).unwrap_or_else(|error| {
        eprintln!(
            "Could not read the previous judge report. Using PostgreSQL repair cases: {error:#}"
        );
        None
    });
    let legacy = previous
        .as_ref()
        .filter(|old| old.guided_repair && !old.database_cases);
    if let Some(db) = db {
        if let Some(old) = legacy {
            for held in &old.deferred_reviews {
                if let Some(case) = &held.repair {
                    cases::open(db, held.id, held.revision, case)
                        .await
                        .context(cases::Access)?;
                }
            }
        }
        for (held, revision, reviewed) in cases::list(db, &settings.judge.project)
            .await
            .context(cases::Access)?
        {
            let phase = lifecycle::observe(db, &held, revision, reviewed)
                .await
                .context(cases::Access)?;
            match lifecycle::scan(phase) {
                Scan::Forget => {
                    notification::withdraw_obsolete(settings, state.path(), &held)?;
                    cases::close(db, &held).await.context(cases::Access)?;
                }
                Scan::Settle => {
                    if let Err(error) = close_confirmed(settings, state, db, &held).await {
                        eprintln!(
                            "Review saved. Will retry closing case {}: {error:#}",
                            held.id
                        );
                    }
                }
                Scan::WithdrawThenRun => {
                    let notifier =
                        mimir_notifications::Notifier::new(&settings.email, state.path())?;
                    notification::withdraw_obsolete_request(&notifier, &held)?;
                    cases::release_obsolete_request(db, &held)
                        .await
                        .context(cases::Access)?;
                }
                Scan::Eligible => {}
                Scan::Hold => {
                    if phase == Phase::Draft {
                        notification::answer_recovered(settings, state.path(), &held)?;
                    }
                    if lifecycle::mail(phase) == Mail::Remind {
                        let mut notice = held.clone();
                        if let Some(case) = notice
                            .repair
                            .as_mut()
                            .filter(|case| case.dialogue.is_none())
                        {
                            case.diagnostic_id = db.query_opt("SELECT id FROM mimir_failed_review_transcripts WHERE experience_id=$1 AND source_revision=$2 ORDER BY created_at DESC,id DESC LIMIT 1",&[&held.id,&held.revision]).await?.map(|r|r.get(0));
                        }
                        notification::queue_repair(settings, state, &notice);
                    }
                    report.deferred_reviews.push(held);
                }
            }
        }
        report.database_cases = true;
    } else if let Some(old) = legacy {
        for held in &old.deferred_reviews {
            let value = client.tool("get_experience", json!({"id":held.id})).await?;
            if !value.is_null()
                && held
                    .repair
                    .as_ref()
                    .is_some_and(|case| !case.obsolete_request())
            {
                let row = parse_state(value)?;
                if row.experience.id == held.id
                    && still_deferred(held, row.revision, row.reviewed_revision)
                {
                    report.deferred_reviews.push(held.clone());
                }
            }
        }
    }
    Ok(())
}

pub(super) struct WorkerReport {
    pub report: Report,
    pub next: Result<Next>,
    pub ready: std::collections::VecDeque<Entry>,
    pub transcripts: super::transcript::Pending,
    pub prepared: Option<Reply>,
}

pub(super) async fn run_controlled(
    settings: &RuntimeConfig,
    state: &State,
    selected: ExperienceState,
    turn: Entry,
    control: &mut Control,
    repair_requested: bool,
) -> WorkerReport {
    let mut report = Report::new("blocked", 0, 0, 0, 0, 0);
    let mut ready = std::collections::VecDeque::new();
    let mut transcripts = std::collections::HashMap::new();
    let draft_only = turn.preparation == Preparation::Provisional;
    let mut prepared = None;
    let backend: Result<Box<dyn Backend + Send>> = match settings.llm.backend {
        super::config::Backend::Api => super::api::ApiBackend::new(&settings.llm).map(|backend| {
            backend.map_or_else(
                || Box::new(UnavailableBackend) as Box<dyn Backend + Send>,
                |backend| Box::new(backend) as Box<dyn Backend + Send>,
            )
        }),
        _ => super::harness::Harness::new(&settings.llm)
            .map(|backend| Box::new(backend) as Box<dyn Backend + Send>),
    };
    let next = match backend {
        Ok(mut backend) => {
            run_inner(
                settings,
                state,
                backend.as_mut(),
                &mut report,
                Some(selected),
                &mut transcripts,
                &mut ready,
                cases::Storage::Database,
                Some((control, turn)),
                repair_requested.then_some(&mut prepared),
            )
            .await
        }
        Err(error) => Err(error),
    };
    if draft_only {
        // Never promote a failed dialogue into autonomous recovery or a
        // durable question. Keep its provisional answers out of diagnostics.
        prepared.get_or_insert_with(|| {
            Reply::Refused(
                next.as_ref()
                    .err()
                    .map(|error| format!("{error:#}"))
                    .unwrap_or_else(|| {
                        "The judge returned no proposal. Retry or leave the case pending.".into()
                    }),
            )
        });
        transcripts.clear();
    }
    let mut pending = super::transcript::Pending::default();
    pending.extend(&settings.core.database, transcripts.into_values());
    if repair_requested && next.is_ok() {
        pending.flush(&settings.core.database, &mut report).await;
    }
    WorkerReport {
        report,
        next,
        ready,
        transcripts: pending,
        prepared,
    }
}

#[allow(clippy::too_many_arguments)]
async fn run_inner<B: Backend + ?Sized>(
    settings: &RuntimeConfig,
    state: &State,
    backend: &mut B,
    report: &mut Report,
    target: Option<ExperienceState>,
    attempts: &mut std::collections::HashMap<Uuid, super::transcript::Attempt>,
    ready: &mut std::collections::VecDeque<Entry>,
    storage: cases::Storage,
    controlled: Option<(&mut Control, Entry)>,
    mut preparation: Option<&mut Option<Reply>>,
) -> Result<Next> {
    let (mut control, control_turn) = match controlled {
        Some((control, turn)) => (Some(control), Some(turn)),
        None => (None, None),
    };
    let mut client = Client::start(
        &settings.judge.mcp_command,
        &settings.judge.mcp_args,
        &settings.path,
    )
    .await?;
    // Production holds come from the database; unit MCP fixtures have no SQL server.
    let db = storage.connect(&settings.core.database).await?;
    if control.is_some() {
        report.database_cases = db.is_some();
    } else {
        load_deferrals(settings, state, &mut client, db.as_ref(), report).await?;
    }
    let mut arguments = json!({});
    if let Some(count) = settings.judge.batch_size {
        arguments["limit"] = json!(count);
    }
    arguments["exclude_ids"] = json!(report
        .deferred_reviews
        .iter()
        .map(|item| item.id)
        .collect::<Vec<_>>());
    if let Some(project) = &settings.judge.project {
        arguments["project"] = json!(project);
    }
    let scheduled = if target.is_none() {
        ready.pop_front()
    } else {
        None
    };
    let mut retries = Vec::new();
    let mut shared = None;
    let batch: Vec<ExperienceState> = match target {
        Some(selected) => vec![selected],
        None if scheduled.is_some() => {
            let entry = scheduled.as_ref().expect("scheduled turn");
            if report
                .deferred_reviews
                .iter()
                .any(|held| held.id == entry.id && held.revision == entry.revision)
            {
                vec![]
            } else {
                let source = client
                    .tool("get_experience", json!({"id":entry.id}))
                    .await
                    .and_then(|value| {
                        if value.is_null() {
                            Ok(None)
                        } else {
                            parse_state(value).map(Some)
                        }
                    })
                    .and_then(|row| {
                        ensure!(
                            row.as_ref().is_none_or(|r| r.experience.id == entry.id),
                            "source read returned another experience"
                        );
                        Ok(row)
                    });
                let resolution = match source {
                    Ok(Some(row))
                        if entry.pending(&row)
                            && settings
                                .judge
                                .project
                                .as_ref()
                                .is_none_or(|p| *p == row.experience.project) =>
                    {
                        match entry.pending_resolution() {
                            Some(result) => Err(result),
                            None => Ok(vec![row]),
                        }
                    }
                    Ok(_) => Ok(vec![]),
                    Err(error) => Err(entry.failed_read(format!("{error:#}"))),
                };
                match resolution {
                    Ok(rows) => rows,
                    Err(resolution) => {
                        match resolution {
                            Resolution::Requeue(turn) => ready.push_back(turn),
                            Resolution::Shared(next) => return Ok(next),
                            Resolution::Repair(case) => {
                                if let Err(error) =
                                    retain_case(settings, state, db.as_ref(), report, entry, case)
                                        .await
                                {
                                    ready.push_front(entry.clone());
                                    return Err(error);
                                }
                            }
                        }
                        vec![]
                    }
                }
            }
        }
        None => {
            let fetched = client
                .tool("pending_experiences", arguments.clone())
                .await?;
            serde_json::from_value(fetched.clone()).map_err(|error| {
                state::SourceFailure::json(
                    "invalid pending batch",
                    fetched.to_string().as_bytes(),
                    error,
                )
            })?
        }
    };
    ensure!(
        settings
            .judge
            .batch_size
            .is_none_or(|count| batch.len() <= count),
        "MCP returned oversized pending batch"
    );
    let mut seen = std::collections::HashSet::new();
    for item in &batch {
        ensure!(
            item.revision > 0 && item.review_revision >= 0 && seen.insert(item.experience.id),
            "invalid pending batch"
        );
        if let Some(project) = &settings.judge.project {
            ensure!(
                item.experience.project == *project,
                "MCP returned wrong project"
            );
        }
    }
    report.selected = batch.len();
    report.selected_ids = batch.iter().map(|item| item.experience.id).collect();
    report.selected_revisions = batch
        .iter()
        .map(|item| (item.experience.id, item.revision))
        .collect();
    if batch.is_empty() {
        if report.deferred_reviews.is_empty() {
            report.status = "idle".into();
        } else {
            report.status = "blocked".into();
            report.block_reason = Some("review_deferred".into());
        }
        return Ok(if scheduled.is_some() {
            Next::Scan
        } else {
            Next::WorkEvent
        });
    }
    let mut any_failed = false;
    let mut discarded = std::collections::HashSet::new();
    for selected in &batch {
        backend.restart();
        let mut failed = false;
        let mut obstacle = None;
        let turn = scheduled
            .clone()
            .or_else(|| control_turn.clone())
            .unwrap_or_else(|| Entry::first(selected));
        let attempt = attempts
            .entry(selected.experience.id)
            .or_insert_with(|| super::transcript::Attempt::new(selected));
        let previous_answers = match db.as_ref() {
            Some(db) => cases::answers(db, selected.experience.id, selected.revision).await?,
            None => Vec::new(),
        };
        let preparing = preparation.is_some();
        let final_tool = if preparing {
            PREPARE_REVIEW_TOOL
        } else {
            "review_experience"
        };
        let mut last = if let Some(dialogue) = &turn.discussion {
            Some(json!({"kind":"discussion", "answers":previous_answers,
                "conversation":dialogue.messages, "previous_proposal":dialogue.previous,
                "guidance":"You are speaking directly to the operator. Answer their latest question in plain language, explain what the evidence establishes and its limits, and say what changed. Use prepare_review for the complete proposed learning changes with this explanation in rationale. Preserve the previous proposal when answering a question unless the evidence or operator calls for a change. Propose a concrete reusable procedure when warranted. A new belief requires an independently supporting passage. If blocked, ask the user a specific question with context. Never ask them to write a review or lesson. No message grants permission to save."}))
        } else if preparing {
            Some(json!({"kind":"answers", "answers":previous_answers,
                "guidance":"Prepare a draft for the operator. Use prepare_review to return the proposal for approval. In the rationale, state the finding, cite the recorded evidence, and explain what remains uncertain. Ask one specific question only if a missing fact or decision prevents you from preparing a draft."}))
        } else {
            (!previous_answers.is_empty())
                .then(|| json!({"kind":"answers", "answers":previous_answers}))
        };
        let mut window = super::window::Window::default();
        let mut correcting_reply = false;
        let mut invalid_detail = None;
        let mut candidate_rejections = 0;
        let mut candidate_rejection_detail = None;
        let mut last_rejection: Option<(String, String, Option<SourceFailure>)> = None;
        let mut rejected_requests = Vec::new();
        let mut submission_requested = false;
        let mut concluding = false;
        let draft_tools = preparing.then(|| {
            client.allowed_tools().iter().cloned().map(|mut tool| {
                if tool["name"] == "review_experience" {
                    tool["name"] = json!(PREPARE_REVIEW_TOOL);
                    tool["description"] = json!("Return the proposed review to the operator for approval. This draft-only tool cannot save reviews, beliefs, patterns, or other learning changes.");
                }
                tool
            }).collect::<Vec<_>>()
        });
        let submission_tools: Vec<_> = draft_tools
            .as_deref()
            .unwrap_or_else(|| client.allowed_tools())
            .iter()
            .filter(|tool| tool["name"] == final_tool)
            .cloned()
            .collect();
        let mut needs_repair = false;
        let mut corrected_draft = None;
        let mut automatic_submission = None;
        let mut confirmed_review = false;
        let mut repair_explanation = "The judge ended without saving a review.".to_owned();
        loop {
            if let Some(control) = control.as_deref_mut() {
                if let Err(error) = control.resume().await {
                    client.stop().await;
                    return Err(error);
                }
            }
            let continuing_batch = backend.has_pending();
            let next_action = match automatic_submission.take() {
                Some(action) => Ok(action),
                None => {
                    let owns_process = backend.owns_process();
                    let tools = if concluding {
                        &submission_tools
                    } else {
                        draft_tools
                            .as_deref()
                            .unwrap_or_else(|| client.allowed_tools())
                    };
                    let visible;
                    let tools = if concluding {
                        tools
                    } else {
                        visible = window.offer(tools);
                        &visible
                    };
                    let next = backend.next(selected, last.as_ref(), tools);
                    match control.as_deref_mut() {
                        Some(control) if owns_process => {
                            super::process::CANCELLATION
                                .scope(control.stop_signal(), next)
                                .await
                        }
                        Some(control) => tokio::select! {
                            biased;
                            _ = control.stopped() => Err(Superseded.into()),
                            result = next => result,
                        },
                        None => next.await,
                    }
                }
            };
            if next_action.is_ok()
                || next_action
                    .as_ref()
                    .is_err_and(|error| error.is::<SourceFailure>())
            {
                if let Some(control) = control.as_deref_mut() {
                    if let Err(error) = control.result().await {
                        client.stop().await;
                        return Err(error);
                    }
                }
            }
            // Ownership reads are private. No requested operation or evidence
            // result is released until every reference in this turn is admitted.
            let next_action = match next_action {
                Ok(Action::RejectedMessage { source }) => {
                    backend.restart();
                    Err(source.into())
                }
                Ok(action) => {
                    let checks = if continuing_batch {
                        ownership(0, &action).into_iter().collect()
                    } else {
                        backend.ownership_checks(&action)
                    };
                    match check_ownership(&mut client, selected, checks).await {
                        Ok(()) => Ok(action),
                        Err(error) => {
                            backend.restart();
                            if let Some(refusal) = error.downcast_ref::<Refusal>() {
                                let detail = refusal.fault.message.clone();
                                if correcting_reply {
                                    invalid_detail = Some(detail);
                                    break;
                                }
                                last = Some(
                                    json!({"error":"invalid_judge_reply","message":detail,"fault":refusal.fault,
                                "guidance":"Replace the entire turn using only evidence in the selected project."}),
                                );
                                correcting_reply = true;
                                continue;
                            }
                            obstacle = Some(Obstacle::Tool(format!("{error:#}")));
                            break;
                        }
                    }
                }
                Err(error) => Err(error),
            };
            let action = match next_action {
                Err(error) if error.is::<Superseded>() => {
                    client.stop().await;
                    return Err(error);
                }
                Ok(action) => action,
                Err(error) if error.is::<SourceFailure>() => {
                    let source = error
                        .downcast::<SourceFailure>()
                        .expect("classified invalid reply");
                    let detail = format!("{}: {}", source.stage, source.detail);
                    if correcting_reply {
                        invalid_detail = Some(detail);
                        break;
                    }
                    last = Some(
                        json!({"error":"invalid_judge_reply","message":detail,"guidance":"Replace the entire reply using the supplied schema. Nothing was executed. Do not request submission."}),
                    );
                    correcting_reply = true;
                    continue;
                }
                Err(error) => {
                    attempt.model_error(&error);
                    if error.is::<super::window::TooLarge>() {
                        failed = true;
                        let detail = error.to_string();
                        report.block_reason = Some("review_requires_repair".into());
                        report.failure_detail = Some(detail.clone());
                        obstacle = Some(Obstacle::Decision(RepairCase::new(
                            Remedy::EditReview,
                            "The judge input was too large for this review.",
                            detail,
                        )));
                        break;
                    }
                    if candidate_rejections == 0 {
                        failed = true;
                        let delay = error
                            .downcast_ref::<super::harness::ProviderLimit>()
                            .and_then(|limit| {
                                let now = chrono::Local::now();
                                super::provider_resume_delay(
                                    &limit.to_string(),
                                    now.hour() * 60 + now.minute(),
                                )
                                .map(|minutes| {
                                    std::time::Duration::from_secs(u64::from(minutes) * 60)
                                })
                            });
                        let delay = delay.or_else(|| {
                            error
                                .downcast_ref::<super::recovery::ProviderReset>()
                                .map(|r| r.0)
                        });
                        obstacle = Some(Obstacle::Model(format!("{error:#}"), delay));
                        report.block_reason = Some(
                            if delay.is_some()
                                || error
                                    .downcast_ref::<super::harness::ProviderLimit>()
                                    .is_some()
                            {
                                "provider_usage_limit".into()
                            } else {
                                "backend_error".into()
                            },
                        );
                        report.failure_detail = Some(format!("{error:#}"));
                        report.capture_source(&error);
                    }
                    break;
                }
            };
            let returned_review = matches!(action, Action::Review { .. });
            let action = match action {
                Action::Review { rationale, changes } => Action::Tool {
                    name: "review_experience".into(),
                    arguments: super::contract::review_args(selected, &rationale, &changes),
                },
                other => other,
            };
            let tool_name = match &action {
                Action::Tool { name, .. } | Action::RejectedTool { name, .. } => Some(name.clone()),
                _ => None,
            };
            match action {
                Action::Review { .. } => unreachable!("converted to a host operation"),
                Action::CompletionClaim { explanation } if preparing => {
                    attempt.event("explanation", None, json!({"reasoning": explanation}));
                    if concluding {
                        let reason =
                            "The judge explained its finding twice without returning a draft.";
                        attempt.event("missing_submission", None, json!({"reason": reason}));
                        obstacle = Some(Obstacle::NoSubmission(reason.into()));
                        break;
                    }
                    concluding = true;
                    last = Some(json!({"error":"draft_not_returned",
                        "guidance":"Return the finding now using prepare_review. If you cannot prepare the draft from the available evidence, ask the operator for the specific missing information or decision."}));
                }
                Action::CompletionClaim { explanation } => {
                    attempt.event("completion_claim", None, json!({"explanation":explanation}));
                    match observe(&mut client, selected).await {
                        Ok("corrected") => {
                            backend.restart();
                            break;
                        }
                        Ok("confirmed") => {
                            confirmed_review = true;
                            if backend.has_pending() {
                                last = Some(
                                    json!({"status":"confirmed", "guidance":"The review is confirmed. Remaining messages will be delivered."}),
                                );
                                continue;
                            }
                        }
                        Ok("pending") if !submission_requested => {
                            submission_requested = true;
                            concluding = last_rejection.is_none() && candidate_rejections == 0;
                            attempt.event(
                                "submission_requested",
                                Some("review_experience"),
                                json!({"focused": concluding}),
                            );
                            last = Some(json!({
                                "error":"review_not_saved",
                                "message":"There is no saved review for the selected experience revision.",
                                "experience_id":selected.experience.id,
                                "experience_revision":selected.revision,
                                "expected_review_revision":selected.review_revision,
                                "previous_rejection":last_rejection.as_ref().map(|(_, detail, _)| detail),
                                "guidance":"Finish the review now using the source evidence and tool results already available. Call review_experience for the selected experience and revisions. If there is no grounded new belief, omit belief candidates and submit your assessment of the source evidence. Ask a specific question only if a missing fact or decision prevents review. A completion claim does not save a review."
                            }));
                            continue;
                        }
                        Ok("pending") => {
                            if last_rejection.is_none() && candidate_rejections == 0 {
                                let reason = "The judge declared the review finished twice, but never submitted it.";
                                attempt.event(
                                    "missing_submission",
                                    None,
                                    json!({"reason": reason}),
                                );
                                obstacle = Some(Obstacle::NoSubmission(reason.into()));
                            }
                            needs_repair = true;
                            last_rejection.get_or_insert_with(|| (
                                "review_experience".into(),
                                "The judge stopped without saving a review after being asked to submit it.".into(),
                                None,
                            ));
                        }
                        other => {
                            let error = match other {
                                Err(error) => error,
                                Ok(_) => anyhow!("The selected experience is unavailable for review confirmation."),
                            };
                            failed = true;
                            report.block_reason = Some("tool_error".into());
                            report.diagnostic = Some(FailureDiagnostic::new(
                                selected.experience.id,
                                "get_experience",
                                &format!("{error:#}"),
                            ));
                            report.capture_source(&error);
                        }
                    }
                    if !needs_repair || corrected_draft.is_none() {
                        break;
                    }
                }
                Action::Question {
                    recipient: super::interaction::Audience::Host,
                    ..
                } => {
                    backend.restart();
                    let detail = "The host cannot act on prose. Return the finding or request a specific missing fact from the user.";
                    if correcting_reply {
                        invalid_detail = Some(detail.into());
                        break;
                    }
                    correcting_reply = true;
                    last = Some(json!({"error":"invalid_judge_reply","message":detail,
                      "guidance":if preparing {"Call prepare_review to present a draft."} else {"Return a review with rationale and changes_json. Mimir saves it."}}));
                }
                Action::Question {
                    recipient,
                    need,
                    question,
                    context,
                } => {
                    let message = super::interaction::Message::Question {
                        recipient,
                        need,
                        question,
                        context,
                    };
                    attempt.event("question", None, serde_json::to_value(&message)?);
                    let mut case = RepairCase::new(Remedy::AnswerQuestion,
                        "The judge needs an answer before it can finish this review.",
                        "Answer the question in repair. If the review is pending, Mimir will prepare a draft using your answer for you to approve.".into());
                    case.dialogue = Some(message);
                    case.answers = previous_answers.clone();
                    obstacle = Some(Obstacle::Decision(case));
                    break;
                }
                Action::RejectedMessage { .. } => unreachable!("rejected before dispatch"),
                Action::RejectedTool { name, source } => {
                    if name == "review_experience" {
                        corrected_draft = None;
                    }
                    attempt.event(
                        "tool_parse_rejection",
                        Some(&name),
                        json!({
                            "reason":source.detail, "input":source.excerpt
                        }),
                    );
                    repair_explanation =
                        "The judge submitted malformed arguments and did not correct them.".into();

                    // The model already knows its input. Return only the parser's
                    // location and a fixed correction instruction, never the input.
                    last = Some(json!({"error":"invalid_tool_arguments",
                        "message":source.detail,
                        "guidance":"Correct the tool arguments using the supplied schema and resend the call."}));
                    last_rejection = Some((name, source.to_string(), Some(source)));
                }
                Action::Tool { name, arguments } => {
                    if preparing && name == "review_experience" {
                        let reason = "The judge requested publication during draft preparation. No review was saved.";
                        attempt.event("missing_submission", Some(&name), json!({"reason":reason}));
                        obstacle = Some(Obstacle::NoSubmission(reason.into()));
                        break;
                    }
                    if concluding && name != final_tool {
                        let reason = if preparing {
                            format!("The judge requested {name} after being asked to return the draft. No draft was prepared.")
                        } else {
                            format!("The judge tried {name} after declaring the review finished and being asked to submit it. No review was submitted.")
                        };
                        attempt.event("missing_submission", Some(&name), json!({"reason": reason}));
                        obstacle = Some(Obstacle::NoSubmission(reason));
                        break;
                    }
                    concluding = false;
                    if let Some(output) = preparation
                        .as_deref_mut()
                        .filter(|_| name == PREPARE_REVIEW_TOOL)
                    {
                        match model_review(selected, &arguments, "mimir-operator") {
                            Ok(review) => {
                                *output = Some(Reply::Prepared(Box::new(PreparedReview {
                                    expected_review: selected.review_revision,
                                    review,
                                })));
                                attempts.remove(&selected.experience.id);
                                client.stop().await;
                                return Ok(Next::Scan);
                            }
                            Err(error) => {
                                let reason = format!("The proposed review is invalid: {error:#}");
                                attempt.event(
                                    "tool_rejection",
                                    Some(&name),
                                    json!({"reason":reason}),
                                );
                                if last_rejection
                                    .as_ref()
                                    .is_some_and(|(previous, detail, _)| {
                                        *previous == name && *detail == reason
                                    })
                                {
                                    obstacle = Some(Obstacle::NoSubmission(reason));
                                    break;
                                }
                                last = Some(
                                    json!({"error":"invalid_prepared_review", "reason":reason,
                                    "guidance":"Correct the draft and return it using prepare_review."}),
                                );
                                last_rejection = Some((name, reason, None));
                                continue;
                            }
                        }
                    }
                    let submitted_review = (name == "review_experience").then(|| {
                        corrected_draft = None;
                        arguments.clone()
                    });
                    let request = arguments.clone();
                    let outcome = if name == super::window::READ {
                        Ok(window.read(&arguments))
                    } else {
                        scoped_tool(
                            &mut client,
                            selected,
                            &name,
                            arguments,
                            control.as_deref_mut(),
                        )
                        .await
                    };
                    // Some checks depend on the current source and must run in
                    // the store transaction. Only a definite refusal guarantees
                    // no write. Ambiguous outcomes still require readback.
                    if returned_review {
                        let refusal = match &outcome {
                            Ok(value) if value["status"] == "needs_correction" => {
                                Some(value["fault"].clone())
                            }
                            Err(error) => error
                                .downcast_ref::<McpApplicationError>()
                                .map(|e| json!(e.0))
                                .or_else(|| {
                                    error
                                        .downcast_ref::<CandidateConflict>()
                                        .map(|e| json!(e.0))
                                })
                                .or_else(|| {
                                    error
                                        .downcast_ref::<UndeclaredBeliefCandidate>()
                                        .map(|e| json!(e.0))
                                }),
                            _ => None,
                        };
                        if let Some(fault) = refusal {
                            let detail = format!(
                                "Review rejected at {}. {}",
                                fault["path"],
                                fault["message"]
                                    .as_str()
                                    .unwrap_or("Correct the changed fields.")
                            );
                            if correcting_reply {
                                invalid_detail = Some(detail);
                                break;
                            }
                            if backend.has_pending() {
                                backend.restart();
                            }
                            last = Some(
                                json!({"error":"invalid_judge_reply","message":detail,"fault":fault,"guidance":"Return a corrected review. No changes were saved."}),
                            );
                            correcting_reply = true;
                            continue;
                        }
                    }
                    if outcome.as_ref().is_ok_and(|value| {
                        !matches!(
                            value["status"].as_str(),
                            Some("needs_correction" | "needs_input")
                        )
                    }) && !backend.has_pending()
                    {
                        correcting_reply = false;
                    }
                    attempt.event("tool_request", Some(&name), request);
                    match outcome {
                        Err(error) if error.is::<Superseded>() => {
                            client.stop().await;
                            return Err(error);
                        }
                        Ok(value) => {
                            attempt.event("tool_result", Some(&name), value.clone());
                            if value.get("status").and_then(Value::as_str) == Some("needs_input") {
                                failed = true;
                                report.block_reason = Some("needs_input".into());
                                report.failure_detail = Some(
                                    ["reason", "next_action"]
                                        .into_iter()
                                        .filter_map(|field| value[field].as_str())
                                        .collect::<Vec<_>>()
                                        .join(" "),
                                );
                                obstacle = Some(Obstacle::Decision(RepairCase::new(
                                    Remedy::EditReview,
                                    "The review needs a decision before it can be saved.",
                                    report.failure_detail.clone().unwrap_or_default(),
                                )));
                                break;
                            }
                            let correction = value.get("status").and_then(Value::as_str)
                                == Some("needs_correction");
                            if correction {
                                let message = value["fault"]["message"]
                                    .as_str()
                                    .or_else(|| value["reason"].as_str())
                                    .unwrap_or(
                                        "Correct the rejected request using the supplied guidance.",
                                    );
                                let detail =
                                    format!("{message} Field path: {}.", value["fault"]["path"]);
                                repair_explanation = message.to_owned();
                                last_rejection = Some((name.clone(), detail, None));
                            }
                            if name == "review_experience"
                                && !correction
                                && value["discarded"] == true
                            {
                                discarded.insert(selected.experience.id);
                                confirmed_review = true;
                                break;
                            }
                            last = Some(if !super::window::evidence(&name, &value) {
                                value
                            } else {
                                window.present(value)?
                            });
                            // The database acknowledgement is authoritative. A model
                            // need not spend another turn saying it is done.
                            if !correction && name == "review_experience" {
                                match observe(&mut client, selected).await {
                                    Ok("corrected") => {
                                        backend.restart();
                                        break;
                                    }
                                    Ok("confirmed") => confirmed_review = true,
                                    Ok(_) => {
                                        obstacle = Some(Obstacle::NoSubmission(
                                            "The review tool returned without a confirmed review."
                                                .into(),
                                        ))
                                    }
                                    Err(error) => {
                                        failed = true;
                                        obstacle = Some(Obstacle::Tool(format!("{error:#}")));
                                    }
                                }
                                if !confirmed_review || !backend.has_pending() {
                                    break;
                                }
                            }
                        }
                        Err(error)
                            if name == "review_experience"
                                && error.downcast_ref::<CandidateConflict>().is_some() =>
                        {
                            attempt.event(
                                "tool_rejection",
                                Some(&name),
                                json!(format!("{error:#}")),
                            );
                            candidate_rejections += 1;
                            repair_explanation =
                                "The review reused a candidate key with a different declaration."
                                    .into();
                            candidate_rejection_detail = Some(format!("{error:#}"));
                            last = Some(json!({"error":"candidate_key_conflict",
                                "guidance":"A candidate key from an earlier review has a different declaration. Inspect experience_history. Reuse a key only with its exact original kind and declaration; use a new key for a revised claim."}));
                        }
                        Err(error)
                            if error.downcast_ref::<InputRejected>().is_some()
                                || error.downcast_ref::<McpApplicationError>().is_some()
                                || error.downcast_ref::<UndeclaredBeliefCandidate>().is_some()
                                || error.downcast_ref::<Refusal>().is_some()
                                || error.downcast_ref::<SourceFailure>().is_some_and(
                                    |source| source.stage == "invalid review arguments",
                                ) =>
                        {
                            attempt.event(
                                "tool_rejection",
                                Some(&name),
                                json!(format!("{error:#}")),
                            );
                            // Only typed validation faults are correction feedback.
                            // Preserve the exact path, code and explanation.
                            let fault = error
                                .downcast_ref::<McpApplicationError>()
                                .map(|e| &e.0)
                                .or_else(|| {
                                    error
                                        .downcast_ref::<UndeclaredBeliefCandidate>()
                                        .map(|e| &e.0)
                                })
                                .or_else(|| error.downcast_ref::<Refusal>().map(|e| &e.fault));
                            let message = if let Some(input) = error.downcast_ref::<InputRejected>()
                            {
                                input.to_string()
                            } else if let Some(source) = error.downcast_ref::<SourceFailure>() {
                                source.detail.clone()
                            } else if let Some(fault) = fault {
                                fault.message.clone()
                            } else {
                                unreachable!("only classified validation failures reach correction")
                            };
                            last = Some(json!({"error":"invalid_tool_arguments",
                                "message":message,
                                "fault":fault,
                                "guidance":"Correct the tool arguments and resubmit the request. The rejected call changed nothing."}));
                            let focused = fault
                                .filter(|fault| fault.code == Code::QuotationMismatch)
                                .map(|fault| {
                                    SourceFailure::input("quotation_mismatch", &[], &fault.message)
                                });
                            last_rejection = Some((
                                name.clone(),
                                fault.map_or_else(
                                    || format!("{error:#}"),
                                    |fault| {
                                        format!(
                                            "{} Field path: {}.",
                                            fault.message,
                                            json!(fault.path)
                                        )
                                    },
                                ),
                                focused.or_else(|| error.downcast_ref::<SourceFailure>().cloned()),
                            ));
                            let is_undeclared = error.is::<UndeclaredBeliefCandidate>()
                                || error.downcast_ref::<Refusal>().is_some_and(|refusal| {
                                    refusal.kind == RefusalKind::UndeclaredCandidate
                                });
                            if let (true, Some(arguments), Some(fault)) =
                                (is_undeclared, submitted_review.as_ref(), fault)
                            {
                                corrected_draft = repair::correct_pattern_assessments(
                                    &selected.experience.learning_items,
                                    arguments,
                                    fault,
                                );
                            }
                            let is_graph_scope =
                                matches!(name.as_str(), "explain_belief" | "query_intervention")
                                    && fault.is_some_and(|fault| {
                                        fault.code == Code::WrongIdentity
                                            && fault.path == [Segment::Key("id".into())]
                                    });
                            repair_explanation = if is_undeclared {
                                "The review referred to a belief candidate that it did not declare."
                            } else if is_graph_scope {
                                "The judge asked for a graph explanation outside the review's project."
                            } else {
                                "The judge submitted a request Mimir rejected and did not resolve it."
                            }.to_owned();
                        }
                        Err(error) => {
                            attempt.event("tool_error", Some(&name), json!(format!("{error:#}")));
                            failed = true;
                            report.block_reason = Some("tool_error".into());
                            report.diagnostic = Some(FailureDiagnostic::new(
                                selected.experience.id,
                                &name,
                                &format!("{error:#}"),
                            ));
                            report.capture_source(&error);
                            break;
                        }
                    }
                }
            }
            if let (Some(name), Some(feedback)) = (tool_name, last.as_ref()) {
                if feedback.get("error").is_some() || feedback["status"] == "needs_correction" {
                    let rejected = (name, feedback.clone());
                    if rejected_requests.contains(&rejected) {
                        needs_repair = true;
                    } else {
                        rejected_requests.push(rejected);
                        submission_requested = false;
                    }
                }
            }
            if needs_repair {
                if let Some(arguments) = corrected_draft.take() {
                    attempt.event(
                        "automatic_review_correction",
                        Some("review_experience"),
                        json!("Removed assessments that treated declared procedures as beliefs."),
                    );
                    automatic_submission = Some(Action::Tool {
                        name: "review_experience".into(),
                        arguments,
                    });
                    needs_repair = false;
                } else {
                    break;
                }
            }
        }
        if let Some(detail) = invalid_detail {
            // The watcher may write its local status only. Drop the attempt
            // before transcript flushing and skip all durable recovery paths.
            attempts.remove(&selected.experience.id);
            client.stop().await;
            if let Some(output) = preparation.as_deref_mut() {
                *output = Some(Reply::Refused(format!(
                    "Invalid judge reply. {detail} No review was saved."
                )));
            }
            report.pending += 1;
            report.block_reason = Some("invalid_judge_reply".into());
            report.failure_detail = Some(detail.clone());
            report.diagnostic = Some(FailureDiagnostic::new(
                selected.experience.id,
                "judge_reply",
                &detail,
            ));
            return Ok(Next::Scan);
        }
        // AfterAnswer.afterPreparation permits a new genuine question.
        // Any other failure must leave the answered case intact for reopening.
        if turn.preparation == Preparation::Provisional
            || (turn.preparation == Preparation::AfterAnswer
                && !matches!(&obstacle, Some(Obstacle::Decision(case)) if case.user_question()))
        {
            client.stop().await;
            let detail = match obstacle {
                Some(Obstacle::Decision(case)) => {
                    if let Some(message) = &case.dialogue {
                        if let Some(output) = preparation.as_deref_mut() {
                            *output = Some(Reply::Question(repair::dialogue_text(message)));
                        }
                        return Ok(Next::Scan);
                    }
                    case.detail
                }
                Some(
                    Obstacle::Model(reason, _)
                    | Obstacle::NoSubmission(reason)
                    | Obstacle::Tool(reason),
                ) => reason,
                None => last_rejection
                    .map(|(_, reason, _)| reason)
                    .or_else(|| report.diagnostic.as_ref().map(|d| d.detail.clone()))
                    .unwrap_or(repair_explanation),
            };
            bail!("{detail}");
        }
        if needs_repair && !confirmed_review && obstacle.is_none() {
            report
                .block_reason
                .get_or_insert_with(|| "review_requires_repair".into());
        }
        if let Some(Obstacle::Decision(case)) = &obstacle {
            if case.dialogue.is_some() {
                // Deliver every queued question, even if an earlier call has
                // committed the review. Cleanup precedes the durable dialogue.
                client.stop().await;
                retain_case(
                    settings,
                    state,
                    db.as_ref(),
                    report,
                    &Entry::first(selected),
                    case.clone(),
                )
                .await?;
                // A question is not an operational failure or a pending readback.
                attempts.remove(&selected.experience.id);
                client = Client::start(
                    &settings.judge.mcp_command,
                    &settings.judge.mcp_args,
                    &settings.path,
                )
                .await?;
                report.block_reason = Some("review_needs_answer".into());
                any_failed = true;
                continue;
            }
        }
        if confirmed_review {
            attempts.remove(&selected.experience.id);
        }
        if !confirmed_review && obstacle.is_none() && !failed {
            let detail = last_rejection
                .as_ref()
                .map(|(_, detail, _)| detail.clone())
                .or_else(|| candidate_rejection_detail.clone())
                .unwrap_or_else(|| repair_explanation.clone());
            obstacle = Some(Obstacle::Decision(RepairCase::new(
                Remedy::EditReview,
                &repair_explanation,
                detail,
            )));
        }
        if !confirmed_review {
            if let Some(Obstacle::NoSubmission(detail)) = &obstacle {
                report.block_reason = Some("no_submission".into());
                report.diagnostic.get_or_insert_with(|| {
                    FailureDiagnostic::new(selected.experience.id, "review_experience", detail)
                });
            }
            if let Some((name, detail, source)) = last_rejection {
                if report.diagnostic.is_none() {
                    report.diagnostic = Some(FailureDiagnostic::new(
                        selected.experience.id,
                        &name,
                        &detail,
                    ));
                }
                if report.failure_source.is_none() {
                    report.failure_source = source;
                }
                if report.block_reason.is_none() {
                    report.block_reason = Some(
                        if matches!(obstacle, Some(Obstacle::NoSubmission(_))) {
                            "no_submission"
                        } else {
                            "tool_rejected"
                        }
                        .into(),
                    );
                }
            }
        }
        if candidate_rejections > 0 && !confirmed_review && !failed && report.diagnostic.is_none() {
            report.diagnostic = Some(FailureDiagnostic::new(
                selected.experience.id,
                "review_experience",
                candidate_rejection_detail
                    .as_deref()
                    .unwrap_or("review correction was not confirmed"),
            ));
        }
        if !confirmed_review {
            any_failed = true;
            let obstacle = obstacle.unwrap_or_else(|| {
                Obstacle::Tool(
                    report
                        .diagnostic
                        .as_ref()
                        .map(|d| d.detail.clone())
                        .unwrap_or_else(|| "The review tool stopped.".into()),
                )
            });
            if failed {
                client.stop().await;
                client = Client::start(
                    &settings.judge.mcp_command,
                    &settings.judge.mcp_args,
                    &settings.path,
                )
                .await?;
            }
            match observe(&mut client, selected).await {
                Ok("pending") => match obstacle.after_pending_read(turn) {
                    Resolution::Requeue(entry) => retries.push(entry),
                    Resolution::Shared(next) => {
                        shared = Some(next);
                        break;
                    }
                    Resolution::Repair(case) => {
                        report.block_reason = Some("review_requires_repair".into());
                        let mut case = case;
                        case.transcript_pending = attempts.contains_key(&selected.experience.id);
                        retain_case(
                            settings,
                            state,
                            db.as_ref(),
                            report,
                            &Entry::first(selected),
                            case,
                        )
                        .await?;
                    }
                },
                Ok(_) => {
                    attempts.remove(&selected.experience.id);
                }
                Err(_) => retries.push(Entry {
                    task: Task::VerifyOutcome(obstacle),
                    ..turn
                }),
            }
        }
    }
    for selected in &batch {
        // Deletion is the intended final state. Only a positive transaction
        // receipt confirms it. An arbitrary missing row is never confirmation.
        if discarded.contains(&selected.experience.id) {
            attempts.remove(&selected.experience.id);
            report.confirmed += 1;
            continue;
        }
        match observe(&mut client, selected).await {
            Ok(outcome @ ("confirmed" | "corrected")) => {
                let awaiting_answer = outcome == "confirmed"
                    && report.deferred_reviews.iter().any(|pin| {
                        pin.id == selected.experience.id
                            && pin.revision == selected.revision
                            && pin
                                .repair
                                .as_ref()
                                .is_some_and(|case| case.dialogue.is_some())
                    });
                attempts.remove(&selected.experience.id);
                report.deferred_reviews.retain(|pin| {
                    pin.id != selected.experience.id
                        || pin.revision != selected.revision
                        || (awaiting_answer
                            && pin
                                .repair
                                .as_ref()
                                .is_some_and(|case| case.dialogue.is_some()))
                });
                if outcome == "confirmed" {
                    report.confirmed += 1;
                } else {
                    report.corrected += 1;
                }
            }
            Ok("pending") => {
                if let Some(attempt) = attempts.get_mut(&selected.experience.id) {
                    attempt.pending();
                }
                report.pending += 1;
            }
            Ok(_) => report.unavailable += 1,
            Err(error) => {
                report.unavailable += 1;
                report.capture_source(&error);
                if report.diagnostic.is_none() {
                    report.diagnostic = Some(FailureDiagnostic::new(
                        selected.experience.id,
                        "get_experience",
                        &format!("{error:#}"),
                    ));
                }
            }
        }
    }
    report.status = if report.confirmed == report.selected
        && report.corrected == 0
        && report.pending == 0
        && report.unavailable == 0
        && report.deferred_reviews.is_empty()
    {
        "complete"
    } else if report.confirmed > 0 {
        "partial"
    } else {
        "blocked"
    }
    .into();
    if report.status == "complete" {
        // Spec (Mimir.JudgeBatchReadback.reason): a completed readback
        // replaces an earlier blocking reason — the retained diagnostic and
        // failure detail still explain the attempt.
        report.block_reason = None;
    } else if any_failed && report.block_reason.is_none() {
        report.block_reason = Some("incomplete".into());
    }
    if report.status != "complete" && report.block_reason.is_none() {
        report.block_reason = Some(
            if report.corrected > 0 && report.pending == 0 && report.unavailable == 0 {
                "review_source_changed"
            } else if report.deferred_reviews.is_empty() {
                "revision_not_confirmed"
            } else {
                "review_deferred"
            }
            .into(),
        );
    }
    if !retries.is_empty() && scheduled.is_none() && control.is_none() {
        arguments
            .as_object_mut()
            .expect("selection arguments")
            .remove("limit");
        let mut excluded = retries
            .iter()
            .map(|e| e.id)
            .chain(report.deferred_reviews.iter().map(|h| h.id))
            .collect::<std::collections::HashSet<_>>();
        arguments["exclude_ids"] = json!(excluded);
        let waiting: Vec<ExperienceState> =
            serde_json::from_value(client.tool("pending_experiences", arguments).await?)?;
        for row in waiting {
            ensure!(
                settings
                    .judge
                    .project
                    .as_ref()
                    .is_none_or(|p| *p == row.experience.project),
                "MCP returned wrong project"
            );
            ensure!(
                row.revision > 0 && row.review_revision >= 0,
                "MCP returned invalid revision"
            );
            if excluded.insert(row.experience.id) {
                ready.push_back(Entry::first(&row));
            }
        }
    }
    ready.extend(retries);
    if control.is_some() {
        client.stop().await;
    }
    Ok(shared.unwrap_or(Next::Scan))
}

pub(super) async fn retain_case(
    settings: &RuntimeConfig,
    state: &State,
    db: Option<&tokio_postgres::Client>,
    report: &mut Report,
    entry: &Entry,
    mut case: RepairCase,
) -> Result<()> {
    if let Some(db) = db {
        if case.answers.is_empty() {
            case.answers = cases::answers(db, entry.id, entry.revision).await?;
        }
        let mut stored = case.clone();
        stored.transcript_pending = false;
        if let Some(saved) = cases::open(db, entry.id, entry.revision, &stored)
            .await
            .context(cases::Access)?
        {
            case.question_id = saved.question_id;
        } else {
            return Ok(());
        }
    }
    let held = DeferredReview {
        id: entry.id,
        revision: entry.revision,
        repair: Some(case),
    };
    notification::queue_repair(settings, state, &held);
    report
        .deferred_reviews
        .retain(|r| r.id != held.id || r.revision != held.revision);
    report.deferred_reviews.push(held);
    Ok(())
}

#[cfg(test)]
mod tests {
    use anyhow::Context;
    #[allow(dead_code)] // Shared guard also serves integration-test crates.
    mod isolation {
        include!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/support/isolation.rs"
        ));
    }
    use super::*;
    use isolation::SeedLegacyBeliefs;
    use mimir_core::{
        config::Config,
        learning::{Experience, Outcome},
        MimirService,
    };
    use mimir_notifications::config::{Auth, EmailConfig, Tls};
    use std::path::PathBuf;
    use std::sync::Arc;

    #[derive(Clone, Copy)]
    enum Mode {
        Review,
        FalseDone,
        Stale,
        Crash,
        Correct,
        Partial,
    }
    struct Fake {
        mode: Mode,
        calls: usize,
        service: Arc<MimirService>,
    }
    impl Backend for Fake {
        fn restart(&mut self) {}
        fn has_pending(&self) -> bool {
            false
        }
        fn next<'a>(
            &'a mut self,
            selected: &'a ExperienceState,
            _last: Option<&'a Value>,
            _tools: &'a [Value],
        ) -> Pin<Box<dyn Future<Output = Result<Action>> + Send + 'a>> {
            Box::pin(async move {
                self.calls += 1;
                if matches!(self.mode, Mode::Partial) && self.calls > 2 {
                    bail!("fake backend crashed after one review");
                }
                if self.calls > 1 {
                    return Ok(Action::CompletionClaim {
                        explanation: String::new(),
                    });
                }
                match self.mode {
                    Mode::Review | Mode::Stale | Mode::Partial => Ok(Action::Tool {
                        name: "review_experience".into(),
                        arguments: json!({"expected_review_revision": if matches!(self.mode, Mode::Stale) { 99 } else { selected.review_revision },
                            "review":{"experience_id":selected.experience.id,
                                "experience_revision":selected.revision,"reviewer":"untrusted-model",
                                "rationale":"deterministic review of test observation","decision":"accept","evidence_index":0,"candidates":[{"kind":"pattern","key":"readback","situation":"A write may have committed","approach":"Read the stored revision before retrying"}]}}),
                    }),
                    Mode::FalseDone => Ok(Action::CompletionClaim {
                        explanation: String::new(),
                    }),
                    Mode::Crash => bail!("fake backend crashed"),
                    Mode::Correct => {
                        let mut proposal = selected.experience.proposal.clone().unwrap();
                        proposal.decision = "corrected action".into();
                        let updated = proposal.into_experience(selected.experience.id)?;
                        self.service
                            .record_experience(&updated, selected.revision)
                            .await?;
                        Ok(Action::CompletionClaim {
                            explanation: String::new(),
                        })
                    }
                }
            })
        }
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[test]
    fn deferred_revision_is_reconsidered_only_after_change_or_external_review() {
        let item = DeferredReview {
            id: Uuid::new_v4(),
            revision: 2,
            repair: None,
        };
        assert!(still_deferred(&item, 2, 1));
        assert!(!still_deferred(&item, 3, 1));
        assert!(!still_deferred(&item, 2, 2));
    }

    struct MechanicalCorrection {
        calls: usize,
        repair_quotation: bool,
    }

    impl Backend for MechanicalCorrection {
        fn restart(&mut self) {}
        fn has_pending(&self) -> bool {
            false
        }
        fn next<'a>(
            &'a mut self,
            selected: &'a ExperienceState,
            last: Option<&'a Value>,
            _tools: &'a [Value],
        ) -> Pin<Box<dyn Future<Output = Result<Action>> + Send + 'a>> {
            Box::pin(async move {
                self.calls += 1;
                if self.calls == 4 {
                    let feedback = last.context("mechanical correction lost its new rejection")?;
                    ensure!(feedback["fault"]["code"] == "quotation_mismatch");
                    ensure!(
                        feedback["fault"]["path"] == json!(["extracted_items", 0, "statement"])
                    );
                    if self.repair_quotation {
                        return Ok(Action::Tool {
                            name: "review_experience".into(),
                            arguments: json!({"expected_review_revision":selected.review_revision,
                                "review":{"experience_id":selected.experience.id,
                                    "experience_revision":selected.revision,
                                    "reviewer":"fixture","rationale":"corrected quotation",
                                    "candidates":[{"kind":"pattern","key":"procedure",
                                        "situation":"A job is running","approach":"Check the existing job"}]}}),
                        });
                    }
                }
                if self.calls > 1 {
                    return Ok(Action::CompletionClaim {
                        explanation: String::new(),
                    });
                }
                Ok(Action::Tool {
                    name: "review_experience".into(),
                    arguments: json!({"expected_review_revision":selected.review_revision,
                        "review":{"experience_id":selected.experience.id,
                            "experience_revision":selected.revision,
                            "reviewer":"fixture","rationale":"initial review",
                            "candidates":[{"kind":"pattern","key":"procedure",
                                "situation":"A job is running","approach":"Check the existing job"}],
                            "assessments":[{"target":{"candidate_key":"procedure"},
                                "scope":"fixture","rubric":"fixture",
                                "correctness":{"value":0.5,"weight":0},
                                "usefulness":{"value":0,"weight":0},
                                "evidence_indices":[],"rationale":"Fixture assessment"}]}}),
                })
            })
        }
    }

    #[tokio::test]
    async fn mechanical_correction_returns_new_rejection_to_the_judge() {
        use std::os::unix::fs::PermissionsExt;
        let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/judge/retry_fixture.sh");
        for repair_quotation in [true, false] {
            let dir =
                std::env::temp_dir().join(format!("mimir-correction-chain-{}", Uuid::new_v4()));
            std::fs::create_dir(&dir).unwrap();
            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
            let config_path = dir.join("config.toml");
            let review_log = dir.join("reviews.jsonl");
            std::fs::write(&config_path, format!(
                "config_version=1\n[logging]\ndirectory='{}'\n[database]\nhost='127.0.0.1'\nport=1\ndbname='unused'\nuser='unused'\n[judge]\nproject='judge-retry-fixture'\nbatch_size=1\nmcp_command='bash'\nmcp_args=['{}','{}','{}','correction-chain']\n[llm]\nbackend='command'\nmodel='fixture'\ncommand='/bin/true'\n",
                dir.join("logs").display(), fixture.display(), Uuid::new_v4(), review_log.display()
            )).unwrap();
            std::fs::set_permissions(&config_path, std::fs::Permissions::from_mode(0o600)).unwrap();
            let settings = super::super::config::load(Some(&config_path)).unwrap();
            let state = State::lock(dir.join("state")).unwrap().unwrap();
            let mut backend = MechanicalCorrection {
                calls: 0,
                repair_quotation,
            };
            let report = run(&settings, &state, &mut backend).await;
            assert_eq!(backend.calls, if repair_quotation { 4 } else { 5 });
            assert_eq!(report.confirmed, usize::from(repair_quotation));
            assert_eq!(
                std::fs::read_to_string(&review_log)
                    .unwrap()
                    .lines()
                    .count(),
                if repair_quotation { 2 } else { 1 }
            );
            if repair_quotation {
                assert_eq!(report.status, "complete");
                assert!(report.deferred_reviews.is_empty());
            } else {
                let case = report.deferred_reviews[0].repair.as_ref().unwrap();
                assert!(case.explanation.contains("exactly match"));
                assert!(case.detail.contains("statement"));
                assert!(!case.explanation.contains("did not declare"));
            }
            drop(state);
            std::fs::remove_dir_all(dir).unwrap();
        }
    }

    struct ReferenceCorrection {
        calls: usize,
        correct: bool,
    }

    impl Backend for ReferenceCorrection {
        fn restart(&mut self) {}
        fn has_pending(&self) -> bool {
            false
        }
        fn next<'a>(
            &'a mut self,
            selected: &'a ExperienceState,
            last: Option<&'a Value>,
            _tools: &'a [Value],
        ) -> Pin<Box<dyn Future<Output = Result<Action>> + Send + 'a>> {
            Box::pin(async move {
                if self.calls > 0 {
                    let feedback = last.ok_or_else(|| anyhow!("missing validation feedback"))?;
                    ensure!(feedback["error"] == "invalid_tool_arguments");
                    ensure!(
                        feedback["fault"]["path"]
                            == json!([
                                "review",
                                "candidate_feedback",
                                0,
                                "target",
                                "candidate_key"
                            ])
                    );
                    ensure!(feedback["message"]
                        .as_str()
                        .is_some_and(|text| text.contains("fixture-key")));
                }
                self.calls += 1;
                let candidates = if self.calls == 2 && self.correct {
                    json!([{"kind":"belief","key":"fixture-key","content":"fixture conclusion"}])
                } else {
                    json!([])
                };
                Ok(Action::Tool {
                    name: "review_experience".into(),
                    arguments: json!({
                        "expected_review_revision":selected.review_revision,
                        "review":{
                            "experience_id":selected.experience.id,
                            "experience_revision":selected.revision,
                            "reviewer":"fixture",
                            "rationale":"fixture correction",
                            "candidates":candidates,
                            "candidate_feedback":[{"target":{"candidate_key":"fixture-key"},"verdict":"support","weight":0.8}]
                        }
                    }),
                })
            })
        }
    }

    #[derive(Clone, Copy)]
    enum RejectionCase {
        MalformedJson,
        LocalValidation,
        MimirError,
        WrongProject,
        Exhausted,
    }

    struct ToolCorrection {
        case: RejectionCase,
        calls: usize,
    }

    #[derive(Default)]
    struct RepeatedExplanation(usize);
    impl Backend for RepeatedExplanation {
        fn restart(&mut self) {}
        fn has_pending(&self) -> bool {
            false
        }
        fn next<'a>(
            &'a mut self,
            _: &'a ExperienceState,
            last: Option<&'a Value>,
            _: &'a [Value],
        ) -> Pin<Box<dyn Future<Output = Result<Action>> + Send + 'a>> {
            Box::pin(async move {
                self.0 += 1;
                assert!(self.0 <= 2);
                if self.0 == 2 {
                    assert_eq!(last.unwrap()["error"], "invalid_judge_reply");
                }
                Ok(super::super::interaction::Message::Explanation {
                    reasoning: "Ready to save".into(),
                }
                .into_action())
            })
        }
    }

    struct NoReview {
        calls: usize,
    }

    impl Backend for NoReview {
        fn restart(&mut self) {}
        fn has_pending(&self) -> bool {
            false
        }
        fn next<'a>(
            &'a mut self,
            selected: &'a ExperienceState,
            _last: Option<&'a Value>,
            _tools: &'a [Value],
        ) -> Pin<Box<dyn Future<Output = Result<Action>> + Send + 'a>> {
            Box::pin(async move {
                self.calls += 1;
                if self.calls >= 26 {
                    return Ok(Action::CompletionClaim {
                        explanation: String::new(),
                    });
                }
                Ok(Action::Tool {
                    name: "get_experience".into(),
                    arguments: json!({"id":selected.experience.id}),
                })
            })
        }
    }

    impl Backend for ToolCorrection {
        fn restart(&mut self) {}
        fn has_pending(&self) -> bool {
            false
        }
        fn next<'a>(
            &'a mut self,
            selected: &'a ExperienceState,
            last: Option<&'a Value>,
            _tools: &'a [Value],
        ) -> Pin<Box<dyn Future<Output = Result<Action>> + Send + 'a>> {
            Box::pin(async move {
                if matches!(self.case, RejectionCase::Exhausted) && self.calls == 26 {
                    let feedback = last.ok_or_else(|| anyhow!("missing submission instruction"))?;
                    ensure!(feedback["error"] == "review_not_saved");
                    self.calls += 1;
                    return Ok(Action::CompletionClaim {
                        explanation: String::new(),
                    });
                }
                if self.calls > 0 {
                    let feedback = last.ok_or_else(|| anyhow!("missing tool feedback"))?;
                    if matches!(self.case, RejectionCase::WrongProject) {
                        ensure!(feedback["status"] == "needs_correction");
                        ensure!(feedback["fault"]["code"] == "wrong_identity");
                        ensure!(feedback["next_action"]
                            .as_str()
                            .is_some_and(|text| text.contains("resubmit")));
                    } else {
                        ensure!(feedback["error"] == "invalid_tool_arguments");
                    }
                    ensure!(!feedback
                        .to_string()
                        .contains("private fixture database detail"));
                    if matches!(self.case, RejectionCase::LocalValidation) {
                        ensure!(feedback["message"] == "stale review token");
                    }
                    if matches!(self.case, RejectionCase::MimirError) {
                        ensure!(feedback["message"]
                            .as_str()
                            .is_some_and(|message| message.contains("Mimir rejected")));
                    }
                }
                self.calls += 1;
                if matches!(self.case, RejectionCase::Exhausted) && self.calls == 26 {
                    return Ok(Action::CompletionClaim {
                        explanation: String::new(),
                    });
                }
                if self.calls == 1 || matches!(self.case, RejectionCase::Exhausted) {
                    return Ok(match self.case {
                        RejectionCase::MalformedJson | RejectionCase::Exhausted => {
                            let input = "{\"review\": }";
                            let error = serde_json::from_str::<Value>(input).err().unwrap();
                            Action::RejectedTool {
                                name: "review_experience".into(),
                                source: SourceFailure::json(
                                    "invalid harness tool arguments",
                                    input.as_bytes(),
                                    error,
                                ),
                            }
                        }
                        RejectionCase::LocalValidation => Action::Tool {
                            name: "review_experience".into(),
                            arguments: json!({"expected_review_revision":-1}),
                        },
                        RejectionCase::MimirError => Action::Tool {
                            name: "query_relevant".into(),
                            arguments: json!({"project":selected.experience.project,
                                "context":"fixture observation","limit":1}),
                        },
                        RejectionCase::WrongProject => Action::Tool {
                            name: "review_experience".into(),
                            arguments: json!({"expected_review_revision":selected.review_revision,
                                "review":{"experience_id":selected.experience.id,"experience_revision":selected.revision,
                                    "reviewer":"fixture","rationale":"invalid project reference",
                                    "feedback":[{"belief_id":Uuid::new_v4(),"verdict":"support","weight":0.5}]}}),
                        },
                    });
                }
                Ok(Action::Tool {
                    name: "review_experience".into(),
                    arguments: json!({
                        "expected_review_revision":selected.review_revision,
                        "review":{
                            "experience_id":selected.experience.id,
                            "experience_revision":selected.revision,
                            "reviewer":"fixture",
                            "rationale":"corrected tool request"
                        }
                    }),
                })
            })
        }
    }

    #[tokio::test]
    async fn keyed_extractions_reach_mcp_before_postgres_allocation() {
        use std::os::unix::fs::PermissionsExt;

        let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/judge/retry_fixture.sh");
        let dir = std::env::temp_dir().join(format!("mimir-judge-keyed-review-{}", Uuid::new_v4()));
        std::fs::create_dir(&dir).unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
        let request_log = dir.join("requests.jsonl");
        let id = Uuid::new_v4();
        let selected: ExperienceState = serde_json::from_value(json!({
            "experience": {
                "id": id, "project": "judge-retry-fixture", "context": "fixture observation",
                "evidence":["Try a smaller batch."],"action": "review the suggestion", "outcome": "unknown", },
            "revision": 1, "review_revision": 0, "reviewed_revision": 0
        }))
        .unwrap();
        let arguments = json!({
            "expected_review_revision": 0,
            "review": {
                "experience_id": id, "experience_revision": 1, "reviewer": "model-selected",
                "rationale": "review the recorded suggestion",
                "candidates": [{"kind": "belief", "key": "lesson", "content": "A smaller batch may help."}],
                "extracted_items": [{
                    "key": "smaller-batch", "kind": "suggestion", "actor": "user", "statement": "Try a smaller batch.", "conditions": "fixture observation"
                }],
                "assessments": [{
                    "target": {"candidate_key": "lesson"}, "scope": "fixture", "rubric": "fixture",
                    "correctness": {"value": null, "weight": 0},
                    "usefulness": {"value": null, "weight": 0},
                    "evidence_indices": [0], "item_keys": ["smaller-batch"], "rationale": "not tried yet"
                }],

            }
        });
        let mut client = Client::start(
            "bash",
            &[
                fixture.display().to_string(),
                id.to_string(),
                String::new(),
                String::new(),
                request_log.display().to_string(),
            ],
            &dir.join("unused-config.toml"),
        )
        .await
        .unwrap();

        for path in [
            "expected_review_revision",
            "experience_revision",
            "experience_id",
            "key",
        ] {
            let mut invalid = arguments.clone();
            match path {
                "expected_review_revision" => invalid[path] = json!(1),
                "experience_revision" => invalid["review"][path] = json!(2),
                "experience_id" => invalid["review"][path] = json!(Uuid::new_v4()),
                _ => {
                    invalid["review"]["extracted_items"][0]
                        .as_object_mut()
                        .unwrap()
                        .remove("key")
                        .unwrap();
                }
            }
            assert!(
                scoped_tool(&mut client, &selected, "review_experience", invalid, None)
                    .await
                    .is_err(),
                "{path}"
            );
        }

        scoped_tool(
            &mut client,
            &selected,
            "review_experience",
            arguments.clone(),
            None,
        )
        .await
        .expect("key-only extracted items must reach PostgreSQL allocation");
        let requests: Vec<Value> = std::fs::read_to_string(&request_log)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .filter(|request| request["params"]["name"] == "review_experience")
            .collect();
        assert_eq!(
            requests.len(),
            1,
            "invalid requests must remain local refusals"
        );
        let forwarded = &requests[0]["params"]["arguments"]["review"];
        assert_eq!(forwarded["reviewer"], "mimir-judge");
        assert!(forwarded["extracted_items"][0].get("id").is_none());
        assert_eq!(forwarded["extracted_items"][0]["key"], "smaller-batch");
        assert_eq!(
            forwarded["assessments"][0]["item_keys"],
            json!(["smaller-batch"])
        );
        drop(client);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[tokio::test]
    async fn rejected_requests_receive_feedback_and_repeated_defects_open_repair() {
        use std::os::unix::fs::PermissionsExt;

        let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/judge/retry_fixture.sh");
        for case in [
            RejectionCase::MalformedJson,
            RejectionCase::LocalValidation,
            RejectionCase::MimirError,
            RejectionCase::WrongProject,
            RejectionCase::Exhausted,
        ] {
            let id = Uuid::new_v4();
            let dir =
                std::env::temp_dir().join(format!("mimir-judge-tool-feedback-{}", Uuid::new_v4()));
            std::fs::create_dir(&dir).unwrap();
            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
            let config_path = dir.join("config.toml");
            std::fs::write(
                &config_path,
                format!(
                    "config_version=1\n[logging]\ndirectory='{}'\n[database]\nhost='127.0.0.1'\nport=1\ndbname='unused'\nuser='unused'\n[judge]\nproject='judge-retry-fixture'\nbatch_size=1\nmcp_command='bash'\nmcp_args=['{}','{}','{}','{}']\n[llm]\nbackend='command'\nmodel='fixture'\ncommand='/bin/true'\n",
                    dir.join("logs").display(), fixture.display(), id,
                    dir.join("reviews.jsonl").display(),
                    if matches!(case, RejectionCase::WrongProject) { "project-correction" } else { "standard" }
                ),
            )
            .unwrap();
            std::fs::set_permissions(&config_path, std::fs::Permissions::from_mode(0o600)).unwrap();
            let settings = super::super::config::load(Some(&config_path)).unwrap();
            let state = State::lock(dir.join("state")).unwrap().unwrap();
            let mut backend = ToolCorrection { case, calls: 0 };
            let report = run(&settings, &state, &mut backend).await;
            if matches!(case, RejectionCase::Exhausted) {
                assert_eq!(report.status, "blocked");
                assert_eq!(backend.calls, 2);
                assert_eq!(
                    report.block_reason.as_deref(),
                    Some("review_requires_repair")
                );
                assert!(serde_json::to_value(&report).unwrap()["failure_source"]
                    .get("excerpt")
                    .is_none());
            } else if matches!(case, RejectionCase::MimirError) {
                assert_eq!(report.status, "blocked");
                assert_eq!(
                    backend.calls, 1,
                    "unclassified database failures are not argument-correction feedback"
                );
                assert_eq!(report.block_reason.as_deref(), Some("tool_error"));
            } else {
                assert_eq!(report.status, "complete");
                assert_eq!(backend.calls, 2);
                assert!(report.diagnostic.is_none());
            }
            drop(state);
            std::fs::remove_dir_all(dir).unwrap();
        }
    }

    #[tokio::test]
    async fn missing_submission_gets_a_fresh_turn_before_repair() {
        use std::os::unix::fs::PermissionsExt;

        let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/judge/retry_fixture.sh");
        let dir = std::env::temp_dir().join(format!("mimir-judge-budget-trace-{}", Uuid::new_v4()));
        std::fs::create_dir(&dir).unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
        let config_path = dir.join("config.toml");
        let experience_id = Uuid::new_v4();
        let write_config = |mode: &str| {
            std::fs::write(
                &config_path,
                format!(
                    "config_version=1\n[logging]\ndirectory='{}'\n[database]\nhost='127.0.0.1'\nport=1\ndbname='unused'\nuser='unused'\n[judge]\nproject='judge-retry-fixture'\nbatch_size=1\nmcp_command='bash'\nmcp_args=['{}','{}','{}','{}']\n[llm]\nbackend='command'\nmodel='fixture'\ncommand='/bin/true'\n",
                    dir.join("logs").display(),
                    fixture.display(),
                    experience_id,
                    dir.join("reviews.jsonl").display(),
                    mode
                ),
            )
            .unwrap();
            std::fs::set_permissions(&config_path, std::fs::Permissions::from_mode(0o600)).unwrap();
        };
        write_config("standard");
        std::fs::create_dir(dir.join("logs")).unwrap();
        let settings = super::super::config::load(Some(&config_path)).unwrap();
        let state = State::lock(dir.join("state")).unwrap().unwrap();
        #[derive(Default)]
        struct HostRequests(usize);
        impl Backend for HostRequests {
            fn restart(&mut self) {}
            fn has_pending(&self) -> bool {
                false
            }
            fn next<'a>(
                &'a mut self,
                _: &'a ExperienceState,
                last: Option<&'a Value>,
                _: &'a [Value],
            ) -> Pin<Box<dyn Future<Output = Result<Action>> + Send + 'a>> {
                Box::pin(async move {
                    self.0 += 1;
                    if self.0 == 1 {
                        return Ok(Action::Question {
                            need: None,
                            recipient: super::super::interaction::Audience::Host,
                            question: "Save".into(),
                            context: "Ready".into(),
                        });
                    }
                    assert_eq!(self.0, 2);
                    assert_eq!(last.unwrap()["error"], "invalid_judge_reply");
                    Ok(super::super::interaction::Message::Obstacle {
                        recipient: super::super::interaction::Audience::User,
                        reason: "Ready".into(),
                        requested_remedy: "Save".into(),
                    }
                    .into_action())
                })
            }
        }
        let host_state = State::lock(dir.join("host")).unwrap().unwrap();
        let mut host = HostRequests::default();
        let refused = run(&settings, &host_state, &mut host).await;
        assert_eq!(host.0, 2);
        assert_eq!(refused.block_reason.as_deref(), Some("invalid_judge_reply"));
        assert!(refused.deferred_reviews.is_empty());
        assert!(!dir.join("reviews.jsonl").exists());
        drop(host_state);
        let explanation_state = State::lock(dir.join("explanations")).unwrap().unwrap();
        let mut repeated = RepeatedExplanation::default();
        let stopped = run(&settings, &explanation_state, &mut repeated).await;
        assert_eq!(repeated.0, 2);
        assert!(stopped.deferred_reviews.is_empty());
        assert_eq!(stopped.block_reason.as_deref(), Some("invalid_judge_reply"));
        assert!(stopped.diagnostics_id.is_none());
        drop(explanation_state);
        let mut backend = NoReview { calls: 0 };
        let mut session = Session::default();
        let (initial, _) = run_batch(
            &settings,
            &state,
            &mut backend,
            None,
            &mut session,
            cases::Storage::Fixture,
        )
        .await;
        assert_eq!(initial.pending, 1);
        assert!(initial.deferred_reviews.is_empty());
        assert_eq!(backend.calls, 27);
        assert!(session
            .ready
            .front()
            .is_some_and(|entry| entry.id == experience_id && entry.fresh));
        let (failed, _) = run_batch(
            &settings,
            &state,
            &mut NoReview { calls: 0 },
            None,
            &mut session,
            cases::Storage::Fixture,
        )
        .await;
        assert_eq!(failed.status, "blocked");
        assert_eq!(
            failed.block_reason.as_deref(),
            Some("review_requires_repair")
        );
        assert_eq!(failed.pending, 1);
        assert_eq!(failed.deferred_reviews.len(), 1);
        assert!(failed.diagnostic.is_some());
        assert_eq!(backend.calls, 27);
        assert!(failed.diagnostics_id.is_none());
        let legacy = state.path().join("judge-diagnostics.json");
        assert!(!legacy.exists());
        let legacy_content = b"{\"attempts\":[]}";
        std::fs::write(&legacy, legacy_content).unwrap();
        std::fs::set_permissions(&legacy, std::fs::Permissions::from_mode(0o600)).unwrap();

        // The deferred pin is excluded from subsequent selections: the next
        // batch is empty and makes no model calls instead of re-selecting
        // the same experience.
        let mut parked = NoReview { calls: 0 };
        let excluded = run(&settings, &state, &mut parked).await;
        assert_eq!(excluded.status, "blocked");
        assert_eq!(excluded.block_reason.as_deref(), Some("review_deferred"));
        assert_eq!(excluded.selected, 0);
        assert_eq!(excluded.pending, 0);
        assert_eq!(parked.calls, 0);

        // A later source correction lets the watcher complete a fresh review.
        write_config("revision-bump");
        let settings = super::super::config::load(Some(&config_path)).unwrap();
        let mut recovery = ToolCorrection {
            case: RejectionCase::LocalValidation,
            calls: 0,
        };
        let completed = run(&settings, &state, &mut recovery).await;
        assert_eq!(completed.status, "complete");
        assert!(completed.deferred_reviews.is_empty());
        assert_eq!(std::fs::read(legacy).unwrap(), legacy_content);
        assert!(state::read_failure(state.path()).unwrap().is_some());
        drop(state);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[tokio::test]
    async fn undeclared_candidate_is_refused_before_mcp_and_pending_readback_defers() {
        use std::os::unix::fs::PermissionsExt;

        let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/judge/retry_fixture.sh");
        for (correct, expected_status) in [(true, "complete"), (false, "blocked")] {
            let id = Uuid::new_v4();
            let dir = std::env::temp_dir().join(format!("mimir-judge-retry-{}", Uuid::new_v4()));
            std::fs::create_dir(&dir).unwrap();
            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
            let config_path = dir.join("config.toml");
            let review_log = dir.join("review-calls.log");
            std::fs::write(
                &config_path,
                format!(
                    "config_version=1\n[logging]\ndirectory='{}'\n[database]\nhost='127.0.0.1'\nport=1\ndbname='unused'\nuser='unused'\n[judge]\nproject='judge-retry-fixture'\nbatch_size=1\nmcp_command='bash'\nmcp_args=['{}','{}','{}']\n[llm]\nbackend='command'\nmodel='fixture'\ncommand='/bin/true'\n",
                    dir.join("logs").display(), fixture.display(), id, review_log.display()
                ),
            )
            .unwrap();
            std::fs::set_permissions(&config_path, std::fs::Permissions::from_mode(0o600)).unwrap();
            let settings = super::super::config::load(Some(&config_path)).unwrap();
            let state = State::lock(dir.join("state")).unwrap().unwrap();
            let mut backend = ReferenceCorrection { calls: 0, correct };
            let report = run(&settings, &state, &mut backend).await;
            assert_eq!(report.status, expected_status, "correct={correct}");
            assert_eq!(backend.calls, 2);
            assert_eq!(report.confirmed, usize::from(correct));
            assert_eq!(
                std::fs::read_to_string(&review_log)
                    .unwrap_or_default()
                    .lines()
                    .count(),
                usize::from(correct),
                "invalid review must not reach MCP"
            );
            if !correct {
                assert_eq!(
                    report.block_reason.as_deref(),
                    Some("review_requires_repair")
                );
                assert_eq!(report.pending, 1);
                assert_eq!(
                    report.deferred_reviews.len(),
                    1,
                    "the pending readback defers the unreviewed experience"
                );
                assert!(report
                    .diagnostic
                    .as_ref()
                    .is_some_and(|value| value.detail.contains("declared in this review")));
            } else {
                assert!(report.diagnostic.is_none());
            }
            drop(state);
            std::fs::remove_dir_all(dir).unwrap();
        }
    }

    struct GraphScopeCorrection {
        calls: usize,
        global: Uuid,
        owned: Uuid,
    }

    impl Backend for GraphScopeCorrection {
        fn restart(&mut self) {}
        fn has_pending(&self) -> bool {
            false
        }
        fn next<'a>(
            &'a mut self,
            selected: &'a ExperienceState,
            last: Option<&'a Value>,
            _tools: &'a [Value],
        ) -> Pin<Box<dyn Future<Output = Result<Action>> + Send + 'a>> {
            Box::pin(async move {
                let action = match self.calls {
                    0 => ("get_belief", json!({"id":self.global})),
                    1 => {
                        let belief = last.context("missing global belief")?;
                        ensure!(belief["id"] == self.global.to_string());
                        ensure!(belief.get("project").is_some_and(Value::is_null));
                        (
                            "explain_belief",
                            json!({"id":self.global,"limit":1,"offset":0}),
                        )
                    }
                    2 | 3 => {
                        let feedback = last.context("missing scope correction")?;
                        ensure!(feedback["error"] == "invalid_tool_arguments");
                        ensure!(feedback["message"].as_str().is_some_and(
                            |text| text.contains("Use a belief from the selected project")
                        ));
                        if self.calls == 2 {
                            ("query_intervention", json!({"id":self.global,"value":0.6}))
                        } else {
                            (
                                "explain_belief",
                                json!({"id":self.owned,"limit":1,"offset":0}),
                            )
                        }
                    }
                    4 => {
                        let explanation = last.context("missing project belief explanation")?;
                        ensure!(explanation["incoming_edges"].is_array());
                        (
                            "review_experience",
                            json!({
                                "expected_review_revision":selected.review_revision,
                                "review":{"experience_id":selected.experience.id,
                                    "experience_revision":selected.revision,"reviewer":"fixture",
                                    "rationale":"completed review after correcting graph scope","decision":"accept","evidence_index":0,"candidates":[{"kind":"pattern","key":"readback","situation":"A write may have committed","approach":"Read the stored revision before retrying"}]}
                            }),
                        )
                    }
                    _ => {
                        return Ok(Action::CompletionClaim {
                            explanation: String::new(),
                        })
                    }
                };
                self.calls += 1;
                Ok(Action::Tool {
                    name: action.0.into(),
                    arguments: action.1,
                })
            })
        }
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn broken_outcome_read_retains_the_same_repair_in_both_runners() -> Result<()> {
        use super::super::{parallel, HostedBatch};
        let fixture = isolation::fixture();
        let path = fixture.root.join("config.toml");
        let core = Config::load_from_path(&path)?;
        fixture.assert_database(&core.database);
        let service = Arc::new(MimirService::connect(&core).await?);
        let db = cases::connect(&core.database).await?;
        for parallel_run in [false, true] {
            let project = format!("broken-read-{}", Uuid::new_v4());
            let experience = Experience {
                id: Uuid::new_v4(),
                project: project.clone(),
                context: "test incident".into(),
                action: "checked result".into(),
                outcome: Outcome::Success,
                evidence: vec!["isolated test receipt".into()],
                belief_ids: vec![],
                pattern_id: None,
                proposal: None,
                learning_items: vec![],
            };
            let id = service
                .create_experience(&experience.with_identity(()))
                .await?
                .experience
                .id;
            let row = service.get_experience(id).await?.unwrap();
            let mut settings = super::super::config::load(Some(&path))?;
            settings.judge.project = Some(project.clone());
            settings.judge.mcp_command = "bash".into();
            settings.judge.mcp_args = vec![
                format!("{}/src/judge/retry_fixture.sh", env!("CARGO_MANIFEST_DIR")),
                id.to_string(),
                String::new(),
                "broken-read".into(),
            ];
            let state = Arc::new(State::lock(fixture.root.join(&project))?.unwrap());
            let mut session = Session::default();
            session.select_scope(&settings);
            session.ready.push_back(Entry {
                task: Task::VerifyOutcome(Obstacle::Tool("reply lost".into())),
                ..Entry::first(&row)
            });
            let report = if parallel_run {
                let mut subscription =
                    mimir_core::db::WorkSubscription::subscribe(&core.database).await?;
                let (_send, mut requests) = tokio::sync::mpsc::channel(1);
                let hosted = HostedBatch {
                    subscription: &mut subscription,
                    requests: &mut requests,
                    initial: None,
                    incarnation: Uuid::new_v4(),
                    watch_controls: None,
                };
                tokio::time::timeout(
                    std::time::Duration::from_secs(30),
                    parallel::run(Arc::new(settings), state, &mut session, hosted),
                )
                .await??
                .0
            } else {
                let mut backend = Fake {
                    mode: Mode::Crash,
                    calls: 0,
                    service: service.clone(),
                };
                let (report, _) = run_batch(
                    &settings,
                    &state,
                    &mut backend,
                    None,
                    &mut session,
                    cases::Storage::Database,
                )
                .await;
                assert_eq!(backend.calls, 0);
                report
            };
            assert_eq!(report.selected, 0);
            assert!(session.ready.is_empty());
            let saved = cases::list(&db, &Some(project.clone())).await?;
            assert_eq!(
                saved.len(),
                1,
                "parallel={parallel_run}, failure={:?}",
                report.failure_detail
            );
            let held = &saved[0].0;
            assert_eq!((held.id, held.revision), (id, row.revision));
            assert!(matches!(
                held.repair.as_ref().unwrap().remedy,
                Remedy::RestoreRead
            ));
            service.delete_project(&project).await?;
        }
        Ok(())
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn isolated_mcp_review_cycle() {
        let fixture = isolation::fixture();
        let path = fixture.root.join("config.toml");
        let binary = fixture.mcp.clone();
        let project = format!("step5-{}", Uuid::new_v4());
        let mut settings = super::super::config::load(Some(&path)).unwrap();
        settings.judge.project = Some(project.clone());
        settings.judge.mcp_command = binary;
        settings.judge.batch_size = Some(1);
        let core = Config::load_from_path(&settings.path).unwrap();
        fixture.assert_database(&core.database);
        let service = Arc::new(MimirService::connect(&core).await.unwrap());
        let state_path = fixture
            .root
            .join(format!("runner-state-{}", Uuid::new_v4()));
        let state = State::lock(state_path.clone()).unwrap().unwrap();
        let make_experience = || {
            super::super::observed(&project, "Check the stored result")
                .with_identity(Uuid::new_v4())
        };
        let e = make_experience();
        let e = service
            .create_experience(&e.clone().with_identity(()))
            .await
            .unwrap()
            .experience;
        let global = service
            .seed_legacy_belief(
                "global scope fixture",
                0.6,
                0.5,
                mimir_core::graph::MemoryType::Fact,
            )
            .await
            .unwrap();
        let owned = service
            .seed_legacy_belief_in_project(
                "project scope fixture",
                0.6,
                0.5,
                &project,
                mimir_core::graph::MemoryType::Fact,
            )
            .await
            .unwrap();
        let mut scope = GraphScopeCorrection {
            calls: 0,
            global: global.id,
            owned: owned.id,
        };
        let success = run(&settings, &state, &mut scope).await;
        // Global beliefs affect every subsequent project in this shared fixture.
        assert!(service.delete_belief(global.id).await.unwrap());
        assert_eq!(success.status, "complete");
        assert_eq!(success.confirmed, 1);
        assert_eq!(scope.calls, 5);
        let committed = service.get_experience(e.id).await.unwrap().unwrap();
        assert_eq!(committed.reviewed_revision, 1);
        let history = service.experience_history(e.id).await.unwrap();
        assert_eq!(history["reviews"].as_array().unwrap().len(), 1);
        assert_eq!(committed.review_revision, 1);
        let mut fake = Fake {
            mode: Mode::Review,
            calls: 0,
            service: service.clone(),
        };
        let idle = run(&settings, &state, &mut fake).await;
        assert_eq!(idle.status, "idle");
        assert_eq!(fake.calls, 0);
        assert_eq!(
            super::super::state::read(&state_path)
                .unwrap()
                .unwrap()
                .status,
            "idle"
        );

        let mut correction = e.proposal.clone().unwrap();
        correction.outcome = Outcome::Failure;
        correction.observation = "The first read was stale".into();
        correction.evidence = vec![mimir_core::proposal::Evidence::UserFeedback {
            decision: "accept the first read".into(),
            feedback: "the first read was stale".into(),
        }];
        let corrected = correction.into_experience(e.id).unwrap();
        service.record_experience(&corrected, 1).await.unwrap();
        fake.calls = 0;
        let correction = run(&settings, &state, &mut fake).await;
        assert_eq!(correction.status, "complete");
        assert_eq!(correction.confirmed, 1);
        assert_eq!(
            service
                .get_experience(e.id)
                .await
                .unwrap()
                .unwrap()
                .reviewed_revision,
            2
        );

        for mode in [Mode::FalseDone, Mode::Stale, Mode::Crash, Mode::Correct] {
            let e = make_experience();
            let e = service
                .create_experience(&e.clone().with_identity(()))
                .await
                .unwrap()
                .experience;
            let mut backend = Fake {
                mode,
                calls: 0,
                service: service.clone(),
            };
            let report = run(&settings, &state, &mut backend).await;
            assert_eq!(report.status, "blocked");
            if matches!(mode, Mode::Correct) {
                assert_eq!(report.corrected, 1);
            }
            // Clear only this test project's unfinished item before the next case.
            let latest = service.get_experience(e.id).await.unwrap().unwrap();
            let review = mimir_core::learning::Review {
                experience_id: e.id,
                experience_revision: latest.revision,
                reviewer: "test-cleanup".into(),
                rationale: "finish isolated fixture".into(),
                feedback: vec![],
                links: vec![],
                superseded_beliefs: vec![],
                candidates: vec![],
                candidate_feedback: vec![],
                candidate_links: vec![],
                assessments: vec![],
                extracted_items: vec![],
                decision: Some(mimir_core::proposal::Decision::Reject),
                evidence_index: None,
                unresolved_items: vec![],
            };
            service
                .review_experience(&review, latest.review_revision)
                .await
                .unwrap();
        }
        settings.judge.batch_size = Some(2);
        let first = make_experience();
        let second = make_experience();
        let first = service
            .create_experience(&first.clone().with_identity(()))
            .await
            .unwrap()
            .experience;
        let second = service
            .create_experience(&second.clone().with_identity(()))
            .await
            .unwrap()
            .experience;
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let port = listener.local_addr().unwrap().port();
        settings.email = EmailConfig {
            enabled: true,
            host: Some("127.0.0.1".into()),
            port: Some(port),
            tls: Some(Tls::Starttls),
            from_address: Some("mimir@example.test".into()),
            to: vec!["owner@example.test".into()],
            username: None,
            auth: Some(Auth::None),
            password: None,
            oauth: None,
            daily_report_at: None,
            timeout_seconds: 2,
            retry_seconds: 5,
            max_attempts: 3,
        };
        let mut partial = Fake {
            mode: Mode::Partial,
            calls: 0,
            service: service.clone(),
        };
        let report = run(&settings, &state, &mut partial).await;
        assert_eq!(report.status, "partial");
        assert_eq!(report.confirmed, 1);
        assert_eq!(report.pending, 1);
        assert_eq!(report.notification, "not_needed");
        let reviewed = service
            .get_experience(first.id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision
            + service
                .get_experience(second.id)
                .await
                .unwrap()
                .unwrap()
                .reviewed_revision;
        assert_eq!(reviewed, 1);
        assert_eq!(
            listener.accept().unwrap_err().kind(),
            std::io::ErrorKind::WouldBlock,
            "standalone review must queue mail without connecting to SMTP"
        );
        service.delete_project(&project).await.unwrap();
        drop(state);
        std::fs::remove_dir_all(state_path).unwrap();
    }
}
