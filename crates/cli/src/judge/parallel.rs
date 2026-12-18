//! Drive review attempts independently while giving the coordinator sole
//! authority over admission, corrections, and forwarding publication.

use super::{
    attempt_control::{Control, Event, Superseded},
    cases,
    config::RuntimeConfig,
    lifecycle::{self, Effect, Phase, Request},
    mailbox::{Command, Reply, RequestHandle, Selection},
    mcp::Client,
    recovery::{Entry, Next, Preparation, Session},
    runner::{self, WorkerReport},
    state::{Report, State},
};
use anyhow::{bail, ensure, Context, Result};
use mimir_core::{
    judge_coordination::{Coordinator, ReviewCycle, Ticket},
    learning::{ExperienceState, Review},
};
use serde_json::json;
use std::{
    collections::{HashMap, HashSet, VecDeque},
    num::NonZeroUsize,
    sync::Arc,
};
use tokio::{
    sync::{mpsc, oneshot, watch},
    task::{JoinHandle, JoinSet},
};
use uuid::Uuid;

const WORKERS: usize = 4;
const PAGE: usize = 16;

struct Running {
    ticket: Ticket,
    stop: watch::Sender<bool>,
    respond: Option<oneshot::Sender<Reply>>,
}

struct RepairGuard {
    selection: Box<Selection>,
    disconnect: Option<watch::Receiver<bool>>,
}

impl Selection {
    async fn check_current(&self, db: &tokio_postgres::Client) -> Result<()> {
        let row = db
            .query_opt(
                "SELECT c.remedy FROM mimir_review_repair_cases c
             JOIN mimir_experiences e ON e.id=c.experience_id AND e.revision=c.source_revision
             WHERE e.id=$1 AND e.revision=$2 AND e.project=$3 AND e.review_revision=$4
               AND e.reviewed_revision < e.revision",
                &[
                    &self.held.id,
                    &self.held.revision,
                    &self.project,
                    &self.prior_review,
                ],
            )
            .await?
            .context(
                "The source or review changed after the repair was prepared. Reopen the case.",
            )?;
        let current: super::state::RepairCase = serde_json::from_value(row.try_get(0)?)?;
        ensure!(
            Some(&current) == self.held.repair.as_ref(),
            "The outstanding case changed. Reopen it to see the current action."
        );
        Ok(())
    }
}

struct Job {
    guard: Option<RepairGuard>,
    snapshot: ExperienceState,
    entry: Entry,
    review: Option<Review>,
    respond: Option<oneshot::Sender<Reply>>,
}

impl Job {
    fn pending(snapshot: ExperienceState, entry: Entry) -> Self {
        Self {
            guard: None,
            snapshot,
            entry,
            review: None,
            respond: None,
        }
    }
}

fn restore_pending(ready: &mut VecDeque<Entry>, pending: VecDeque<Job>) {
    for job in pending.into_iter().rev() {
        ready.push_front(job.entry);
    }
}

enum ReadyRepair {
    Complete(Reply),
    Answered {
        saved: Box<cases::SavedAnswer>,
        reviewed: bool,
    },
    Attempt {
        preparation: Preparation,
        guard: RepairGuard,
        snapshot: Box<ExperienceState>,
        review: Option<Box<Review>>,
        discussion: Option<Box<super::mailbox::Discussion>>,
    },
}

async fn inspect_repair(
    settings: &RuntimeConfig,
    state: &State,
    id: Uuid,
    revision: i64,
) -> Result<Reply> {
    let settings_db = &settings.core.database;
    let connection = cases::connect(settings_db).await?;
    let store = mimir_core::store::AgeStore::new(connection, settings_db.dbname.clone())?;
    let current = store.get_experience(id).await?;
    ensure!(
        current.as_ref().is_none_or(|row| in_scope(settings, row)),
        "the selected experience is outside the judge scope"
    );
    let held = if current.is_some() {
        cases::lookup(&settings.core.database, id, revision)
            .await?
            .or_else(|| {
                super::state::read(state.path())
                    .ok()
                    .flatten()
                    .filter(|report| !report.database_cases && report.guided_repair)
                    .and_then(|report| {
                        report.deferred_reviews.into_iter().find(|held| {
                            held.id == id && held.revision == revision && held.repair.is_some()
                        })
                    })
            })
    } else {
        None
    };
    Ok(Reply::Inspection {
        current: current.map(Box::new),
        held: held.map(Box::new),
    })
}

async fn prepare_repair(
    settings: &RuntimeConfig,
    state: &State,
    command: Command,
) -> Result<ReadyRepair> {
    let (selection, request) = match &command {
        Command::InspectRepair { id, revision } => {
            return inspect_repair(settings, state, *id, *revision)
                .await
                .map(ReadyRepair::Complete);
        }
        Command::Prepare {
            selection,
            discussion,
            ..
        } => (
            selection,
            if discussion.is_some() {
                Request::Discuss
            } else {
                Request::Prepare
            },
        ),
        Command::Replace { selection, .. } => (selection, Request::Submit),
        Command::Answer { selection, .. } => (selection, Request::Answer),
    };
    let id = selection.held.id;
    let revision = selection.held.revision;
    let mut reader = connect_mcp(settings).await?;
    let snapshot = row(&mut reader, id).await;
    reader.stop().await;
    let snapshot = snapshot?.context("The selected experience is unavailable.")?;
    ensure!(
        in_scope(settings, &snapshot)
            && snapshot.experience.id == id
            && snapshot.revision == revision
            && snapshot.experience.project == selection.project
            && snapshot.review_revision == selection.prior_review,
        "The source or review changed after the repair was prepared. Reopen the case."
    );
    let database = cases::connect(&settings.core.database).await?;
    let phase = lifecycle::observe(
        &database,
        &selection.held,
        snapshot.revision,
        snapshot.reviewed_revision,
    )
    .await?;
    let effect = lifecycle::admit(phase, request);
    ensure!(
        effect != Effect::Refuse,
        "This action is no longer available. Reopen the case to check the current action."
    );
    let (selection, discussion, disconnect, review, preparation) = match (effect, command) {
        (Effect::RecordAnswer, Command::Answer { selection, answer }) => {
            let saved = cases::answer(&database, &selection, answer).await?;
            if let Err(error) =
                super::notification::question_answered(settings, state.path(), &saved)
            {
                eprintln!(
                    "The answer was saved, but its notification could not be updated: {error:#}"
                );
            }
            return Ok(ReadyRepair::Answered {
                saved: Box::new(saved),
                reviewed: phase == Phase::Followup,
            });
        }
        (Effect::Publish, Command::Replace { selection, review }) => {
            ensure!(
                review.experience_id == id && review.experience_revision == revision,
                "The proposed review belongs to a different observation."
            );
            (selection, None, None, Some(review), Preparation::Ordinary)
        }
        (
            mode,
            Command::Prepare {
                selection,
                discussion,
                disconnect,
            },
        ) => {
            let preparation = match mode {
                Effect::Provisional => Preparation::Provisional,
                Effect::PrepareAnswered => Preparation::AfterAnswer,
                Effect::VerifyService => Preparation::Ordinary,
                _ => bail!("The requested operation cannot prepare a draft."),
            };
            (selection, discussion, disconnect, None, preparation)
        }
        _ => bail!("Invalid repair operation."),
    };
    Ok(ReadyRepair::Attempt {
        preparation,
        guard: RepairGuard {
            selection,
            disconnect,
        },
        snapshot: Box::new(snapshot),
        discussion,
        review,
    })
}

async fn manual(
    settings: &RuntimeConfig,
    state: &State,
    selection: &Selection,
    snapshot: ExperienceState,
    review: Review,
    control: &mut Control,
) -> WorkerReport {
    let result = async {
        let db = cases::connect(&settings.core.database).await?;
        let mut client = connect_mcp(settings).await?;
        let result = async {
            selection.check_current(&db).await?;
            control.result().await?;
            let _submission = control.submit().await?;
            super::repair::submit(&mut client, &snapshot, review).await
        }
        .await;
        client.stop().await;
        result?;
        if let Err(error) = runner::close_confirmed(settings, state, &db, &selection.held).await {
            eprintln!(
                "Review saved. Will retry closing case {}: {error:#}",
                selection.held.id
            );
        }
        Ok::<(), anyhow::Error>(())
    }
    .await;
    let mut report = Report::new("complete", 1, 1, 0, 0, 0);
    report.database_cases = true;
    report.selected_ids.push(snapshot.experience.id);
    report
        .selected_revisions
        .insert(snapshot.experience.id, snapshot.revision);
    WorkerReport {
        report,
        next: result.map(|()| Next::Scan),
        ready: VecDeque::new(),
        transcripts: super::transcript::Pending::default(),
        prepared: None,
    }
}

struct Scan {
    observations: Vec<ExperienceState>,
    candidates: Vec<ExperienceState>,
}

async fn connect_mcp(settings: &RuntimeConfig) -> Result<Client> {
    Client::start(
        &settings.judge.mcp_command,
        &settings.judge.mcp_args,
        &settings.path,
    )
    .await
}

pub(super) async fn row(client: &mut Client, id: Uuid) -> Result<Option<ExperienceState>> {
    let value = client.tool("get_experience", json!({"id":id})).await?;
    if value.is_null() {
        return Ok(None);
    }
    let row = runner::parse_state(value)?;
    ensure!(
        id == row.experience.id,
        "source read returned another experience"
    );
    Ok(Some(row))
}

fn in_scope(settings: &RuntimeConfig, row: &ExperienceState) -> bool {
    settings
        .judge
        .project
        .as_ref()
        .is_none_or(|project| *project == row.experience.project)
}

async fn scan(
    settings: Arc<RuntimeConfig>,
    active: Vec<Uuid>,
    excluded: HashSet<Uuid>,
    limit: usize,
) -> Result<Scan> {
    let mut client = connect_mcp(&settings).await?;
    let mut observations = Vec::new();
    for id in active {
        if let Some(snapshot) = row(&mut client, id).await? {
            observations.push(snapshot);
        }
    }
    if limit == 0 {
        client.stop().await;
        return Ok(Scan {
            observations,
            candidates: Vec::new(),
        });
    }
    let mut arguments = json!({"limit":limit, "exclude_ids": excluded});
    if let Some(project) = &settings.judge.project {
        arguments["project"] = json!(project);
    }
    let result = client.tool("pending_experiences", arguments).await?;
    let candidates: Vec<ExperienceState> =
        serde_json::from_value(result).context("invalid pending review page")?;
    let mut seen = HashSet::new();
    ensure!(
        candidates.len() <= limit
            && candidates
                .iter()
                .all(|snapshot| in_scope(&settings, snapshot)
                    && seen.insert(snapshot.experience.id)
                    && snapshot.reviewed_revision < snapshot.revision
                    && !excluded.contains(&snapshot.experience.id)),
        "invalid pending review page"
    );
    client.stop().await;
    Ok(Scan {
        observations,
        candidates,
    })
}

async fn receive_scan(scan: &mut Option<JoinHandle<Result<Scan>>>) -> Result<Scan> {
    match scan {
        Some(handle) => handle.await?,
        None => std::future::pending().await,
    }
}

fn apply(coordinator: &mut Coordinator<&mut ReviewCycle>, event: Event) {
    match event {
        Event::Result(ticket, reply) => {
            let _ = reply.send(coordinator.result(&ticket));
        }
        Event::Resume(ticket, reply) => {
            let _ = reply.send(coordinator.resume(&ticket));
        }
        Event::Submit(ticket, reply) => {
            let _ = reply.send(coordinator.submit(&ticket));
        }
        Event::Reply(submission, result, reply) => {
            let _ = reply.send(coordinator.publication_reply(&submission, result).is_some());
        }
    }
}

fn merge(report: &mut Report, item: Report) {
    if item.confirmed == 1 && item.selected_ids.len() == 1 {
        let id = item.selected_ids[0];
        report.confirmed_ids.push(id);
    }
    lifecycle::worker_result(report, &item);
    report.confirmed += item.confirmed;
    report.corrected += item.corrected;
    report.pending += item.pending;
    report.unavailable += item.unavailable;
    report.block_reason = report.block_reason.take().or(item.block_reason);
    report.failure_detail = report.failure_detail.take().or(item.failure_detail);
    report.failure_source = report.failure_source.take().or(item.failure_source);
    report.diagnostic = report.diagnostic.take().or(item.diagnostic);
}

#[test]
fn confirmation_removes_only_its_previous_action_before_adding_followups() {
    use super::state::{DeferredReview, Remedy, RepairCase};
    let id = Uuid::new_v4();
    let hold = |revision| DeferredReview {
        id,
        revision,
        repair: None,
    };
    let mut batch = Report::new("blocked", 0, 0, 0, 0, 0);
    batch.deferred_reviews.extend([hold(1), hold(2)]);
    let confirmation = || {
        let mut item = Report::new("complete", 1, 1, 0, 0, 0);
        item.selected_ids.push(id);
        item.selected_revisions.insert(id, 1);
        item
    };
    merge(&mut batch, confirmation());
    assert!(batch.deferred_reviews == [hold(2)]);

    let mut item = confirmation();
    let mut followup = hold(1);
    followup.repair = Some(RepairCase::new(
        Remedy::AnswerQuestion,
        "Question",
        String::new(),
    ));
    item.deferred_reviews.push(followup.clone());
    batch.deferred_reviews.push(hold(1));
    merge(&mut batch, item);
    assert!(batch.deferred_reviews == [hold(2), followup]);
}

pub(super) fn exit_code(report: &Report) -> i32 {
    match report.status.as_str() {
        "idle" | "complete" => 0,
        "partial" | "blocked" => super::INCOMPLETE,
        _ => super::UNAVAILABLE,
    }
}

type RepairResult = (oneshot::Sender<Reply>, Result<ReadyRepair>);

fn prepare(
    tasks: &mut JoinSet<RepairResult>,
    settings: &Arc<RuntimeConfig>,
    state: &Arc<State>,
    request: RequestHandle,
) {
    let settings = settings.clone();
    let state = state.clone();
    tasks.spawn(async move {
        (
            request.respond,
            prepare_repair(&settings, &state, request.command).await,
        )
    });
}

// A database event may refer to an unrelated observation. Only remove
// exclusions for revisions that are no longer pending.
async fn refresh_exclusions(
    database: &tokio_postgres::Client,
    coordinator: &mut Coordinator<&mut ReviewCycle>,
) -> Result<()> {
    if !coordinator.cycle().exhausted().is_empty() {
        let ids: Vec<_> = coordinator.cycle().exhausted().keys().copied().collect();
        let pending: HashMap<Uuid, i64> = database
            .query(
                "SELECT id, revision FROM mimir_experiences
                    WHERE id=ANY($1) AND reviewed_revision < revision",
                &[&ids],
            )
            .await?
            .into_iter()
            .map(|row| (row.get(0), row.get(1)))
            .collect();
        coordinator.retain_pending(&pending);
    }
    Ok(())
}

pub(super) async fn run(
    settings: Arc<RuntimeConfig>,
    state: Arc<State>,
    session: &mut Session,
    hosted: super::HostedBatch<'_>,
) -> Result<(Report, Next)> {
    let super::HostedBatch {
        subscription,
        requests,
        mut initial,
        incarnation,
        mut watch_controls,
    } = hosted;
    // A broken MCP executable is itself repairable. Serve an initial repair
    // inspection before opening the judge's MCP connection.
    if let Some(request) = initial.take() {
        match request.command {
            Command::InspectRepair { id, revision } if request.incarnation == incarnation => {
                let reply = inspect_repair(&settings, &state, id, revision)
                    .await
                    .unwrap_or_else(|error| Reply::Refused(format!("{error:#}")));
                let _ = request.respond.send(reply);
            }
            _ => initial = Some(request),
        }
    }
    let mut report = Report::new("idle", 0, 0, 0, 0, 0);
    let mut client = connect_mcp(&settings).await?;
    let database = cases::connect(&settings.core.database).await?;
    runner::load_deferrals(&settings, &state, &mut client, Some(&database), &mut report).await?;
    let mut coordinator = Coordinator::with_cycle(
        NonZeroUsize::new(WORKERS).expect("positive capacity"),
        &mut session.cycle,
    );
    refresh_exclusions(&database, &mut coordinator).await?;
    client.stop().await;

    let (events, mut replies) = mpsc::channel(WORKERS);
    let mut tasks = JoinSet::new();
    let mut running: Vec<Running> = Vec::new();
    let mut pending = VecDeque::new();
    let mut scan_task = None;
    let mut repairs = JoinSet::new();
    let mut wake = true;
    let mut scanned = false;
    let mut next = Next::Scan;
    let mut unavailable = false;
    let mut refreshing = false;
    let limit = settings.judge.batch_size.unwrap_or(usize::MAX);
    let mut attempted = HashMap::new();
    let mut retired = HashMap::new();

    if let Some(request) = initial {
        if request.incarnation != incarnation {
            let _ = request.respond.send(Reply::Refused(
                "The judge configuration changed. Reopen the command.".into(),
            ));
        } else {
            prepare(&mut repairs, &settings, &state, request);
        }
    }

    // Recovery turns must reread the stored pin before they can be admitted.
    // Keep the pre-existing policy for which turns can run a fresh model.
    // Only process jobs present at the beginning of this pass. Verification
    // work goes behind the existing queue and keeps the original pin.
    for _ in 0..session.ready.len() {
        use super::recovery::Resolution;
        let entry = session
            .ready
            .front()
            .expect("bounded by initial queue")
            .clone();
        let mut client = match connect_mcp(&settings).await {
            Ok(client) => client,
            Err(error) => {
                restore_pending(&mut session.ready, pending);
                return Err(error);
            }
        };
        let snapshot = row(&mut client, entry.id).await;
        client.stop().await;
        let resolution = match snapshot {
            Ok(Some(row)) if entry.pending(&row) && in_scope(&settings, &row) => {
                let resolution = entry.pending_resolution();
                if resolution.is_none() {
                    pending.push_back(Job::pending(row, entry.clone()));
                }
                resolution
            }
            Ok(_) => None,
            Err(error) => Some(entry.failed_read(format!("{error:#}"))),
        };
        match resolution {
            Some(Resolution::Requeue(turn)) => session.ready.push_back(turn),
            Some(Resolution::Shared(shared)) => next = shared,
            Some(Resolution::Repair(case)) => {
                if let Err(error) = runner::retain_case(
                    &settings,
                    &state,
                    Some(&database),
                    &mut report,
                    &entry,
                    case,
                )
                .await
                {
                    restore_pending(&mut session.ready, pending);
                    return Err(error);
                }
            }
            None => {}
        }
        session.ready.pop_front();
        if pending.len() >= PAGE {
            break;
        }
    }

    // A fresh attempt goes behind work that was already waiting when the
    // previous attempt failed. Yield at most one scan so continual arrivals
    // cannot cause the retry to be deferred again.
    if !pending.is_empty() && !session.retry_yielded {
        let excluded = report
            .deferred_reviews
            .iter()
            .map(|hold| hold.id)
            .chain(coordinator.cycle().exhausted().keys().copied())
            .chain(pending.iter().map(|job| job.entry.id))
            .chain(session.ready.iter().map(|turn| turn.id))
            .collect();
        let scan = match scan(settings.clone(), Vec::new(), excluded, limit.min(PAGE)).await {
            Ok(scan) => scan,
            Err(error) => {
                restore_pending(&mut session.ready, pending);
                return Err(error);
            }
        };
        if !scan.candidates.is_empty() {
            for job in pending.drain(..).rev() {
                session.ready.push_front(job.entry);
            }
            session.retry_yielded = true;
            pending.extend(scan.candidates.into_iter().map(|row| {
                let first = Entry::first(&row);
                Job::pending(row, first)
            }));
            scanned = true;
            wake = false;
        }
    } else {
        session.retry_yielded = false;
    }

    loop {
        let excluded: HashSet<_> = report.deferred_reviews.iter().map(|hold| hold.id).collect();
        for _ in 0..pending.len() {
            if refreshing || running.len() == WORKERS {
                break;
            }
            let Some(job) = pending.pop_front() else {
                break;
            };
            let Job {
                guard,
                snapshot,
                entry,
                review,
                respond,
            } = job;
            let id = snapshot.experience.id;
            if review.is_none() && respond.as_ref().is_some_and(oneshot::Sender::is_closed) {
                continue;
            }
            if let Some(guard) = &guard {
                if let Err(error) = guard.selection.check_current(&database).await {
                    if let Some(respond) = respond {
                        let _ = respond.send(Reply::Refused(format!("{error:#}")));
                    }
                    continue;
                }
            }
            if respond.is_some() {
                if let Some(current) = running.iter().find(|job| {
                    job.ticket.pin().experience == id
                        && job.ticket.pin().source_revision == snapshot.revision
                }) {
                    retire(
                        &mut coordinator,
                        &running,
                        &mut retired,
                        &current.ticket,
                        false,
                    );
                    pending.push_back(Job {
                        guard,
                        snapshot,
                        entry,
                        review,
                        respond,
                    });
                    continue;
                }
            }
            for old in coordinator
                .observe(&snapshot)
                .map_err(|_| anyhow::anyhow!("invalid source revisions"))?
            {
                retire(&mut coordinator, &running, &mut retired, &old, true);
            }
            if respond.is_none() {
                // A queued scan can outlive the state it observed. Revalidate
                // the durable case before allowing background publication.
                if !lifecycle::automatic_allowed(&database, &snapshot).await? {
                    continue;
                }
            }
            if guard.is_some() && respond.is_some() {
                coordinator.retry_selected(&snapshot);
            }
            let no_holds = HashSet::new();
            let exclusions = if respond.is_some() {
                &no_holds
            } else {
                &excluded
            };
            let ticket = match coordinator.dispatch(&snapshot, exclusions) {
                Ok(ticket) => ticket,
                Err(error) => {
                    if let Some(respond) = respond {
                        let _ = respond.send(Reply::Refused(format!(
                            "Repair is no longer eligible: {error:?}"
                        )));
                    }
                    continue;
                }
            };
            let (stop, signal) = watch::channel(false);
            let repair_requested = respond.is_some();
            let cancel = stop.clone();
            running.push(Running {
                ticket: ticket.clone(),
                stop,
                respond,
            });
            report.selected += 1;
            report.selected_ids.push(id);
            report.selected_revisions.insert(id, snapshot.revision);
            attempted.insert(id, snapshot.revision);
            let mut control = Control::new(ticket.clone(), events.clone(), signal);
            let settings = settings.clone();
            let state = state.clone();
            tasks.spawn(async move {
                let item = match review {
                    Some(review) => {
                        let selection = &guard
                            .as_ref()
                            .expect("manual reviews have a selection")
                            .selection;
                        manual(&settings, &state, selection, snapshot, review, &mut control).await
                    }
                    None => {
                        let mut disconnect = guard.and_then(|g| g.disconnect);
                        let work = runner::run_controlled(
                            &settings,
                            &state,
                            snapshot,
                            entry,
                            &mut control,
                            repair_requested,
                        );
                        tokio::pin!(work);
                        if let Some(signal) = disconnect.as_mut() {
                            tokio::select! {
                                result = &mut work => return (ticket, result),
                                _ = signal.wait_for(|gone| *gone) => { let _ = cancel.send(true); }
                            }
                        }
                        work.await
                    }
                };
                (ticket, item)
            });
        }

        if wake && scan_task.is_none() && !unavailable && !refreshing {
            let active = running
                .iter()
                .map(|job| job.ticket.pin().experience)
                .collect();
            let excluded = excluded
                .into_iter()
                .chain(coordinator.cycle().exhausted().keys().copied())
                .chain(attempted.keys().copied())
                .chain(session.ready.iter().map(|turn| turn.id))
                .chain(pending.iter().map(|job| job.snapshot.experience.id))
                .collect();
            let size = limit.min(PAGE.saturating_sub(pending.len()));
            if size > 0 || !running.is_empty() {
                scan_task = Some(tokio::spawn(scan(settings.clone(), active, excluded, size)));
            }
            wake = false;
        }
        if tasks.is_empty()
            && repairs.is_empty()
            && scan_task.is_none()
            && (scanned || unavailable)
            && pending.is_empty()
        {
            break;
        }

        if refreshing && tasks.is_empty() && repairs.is_empty() {
            break;
        }
        tokio::select! {
            biased;
            _ = super::watcher::refresh(&mut watch_controls), if !refreshing => {
                refreshing = true;
                next = Next::Reload;
                if let Some(scan) = scan_task.take() {
                    scan.abort();
                    let _ = scan.await;
                }
                for job in &running {
                    coordinator.retire(&job.ticket);
                    let _ = job.stop.send(true);
                }
            }
            event = replies.recv() => {
                if let Some(event) = event { apply(&mut coordinator, event); }
            }
            result = tasks.join_next(), if !tasks.is_empty() => {
                let (ticket, WorkerReport { report: item, next: outcome, ready, transcripts, prepared }) =
                    result.expect("task exists").context("judge worker failed to finish")?;
                if prepared.is_none() && outcome.is_ok()
                    && item.block_reason.as_deref() == Some("invalid_judge_reply") {
                    coordinator.retire_invalid(&ticket, item.failure_detail.clone().unwrap_or_default());
                } else {
                    coordinator.retire(&ticket);
                }
                coordinator.cleaned(&ticket);
                let position = running.iter().position(|job| job.ticket == ticket).expect("active ticket");
                let completed = running.swap_remove(position);
                let pin = ticket.pin();
                let retirement = retired.remove(&(pin.experience, pin.source_revision));
                if let Some(draft) = prepared {
                    if let Some(respond) = completed.respond {
                        let reply = if retirement.is_some() || refreshing {
                            Reply::Refused("The source or watcher changed during preparation. No review was saved.".into())
                        } else {
                            draft
                        };
                        let _ = respond.send(reply);
                    }
                    report.selected -= 1;
                    if let Some(index) = report.selected_ids.iter().rposition(|id| *id == pin.experience) {
                        report.selected_ids.remove(index);
                    }
                    if !report.selected_ids.contains(&pin.experience) {
                        report.selected_revisions.remove(&pin.experience);
                    }
                    continue;
                }
                if let Some(respond) = completed.respond {
                    let response = match &outcome {
                        Ok(_) => Reply::Report { code: exit_code(&item), report: Box::new(item.clone()) },
                        Err(error) => Reply::Refused(format!("{error:#}")),
                    };
                    let _ = respond.send(response);
                }
                if let Some(corrected) = retirement {
                    if corrected { report.corrected += 1; } else { report.pending += 1; }
                } else {
                    match outcome {
                        Ok(continuation) => {
                            if !matches!(continuation, Next::Scan) { next = continuation; }
                            session.ready.extend(ready);
                            session.transcripts.append(transcripts);
                            merge(&mut report, item);
                        }
                        Err(error) if error.is::<Superseded>() => report.pending += 1,
                        Err(error) => {
                            report.unavailable += 1;
                            report.capture_source(&error);
                            report.failure_detail.get_or_insert_with(|| format!("{error:#}"));
                        }
                    }
                }
            }
            result = receive_scan(&mut scan_task) => {
                scan_task = None;
                match result {
                    Ok(scan) => {
                        scanned = true;
                        for snapshot in scan.observations {
                            let old = coordinator.observe(&snapshot)
                                .map_err(|_| anyhow::anyhow!("invalid corrected source revisions"))?;
                            if !old.is_empty() {
                                for ticket in old {
                                    retire(&mut coordinator, &running, &mut retired, &ticket, true);
                                }
                                if in_scope(&settings, &snapshot) {
                                    let first = Entry::first(&snapshot);
                                    pending.push_front(Job::pending(snapshot, first));
                                }
                            }
                        }
                        for row in scan.candidates {
                            let first = Entry::first(&row);
                            pending.push_back(Job::pending(row, first));
                        }
                    }
                    Err(error) => {
                        unavailable = true;
                        next = Next::Reconnect;
                        report.failure_detail.get_or_insert_with(|| format!("{error:#}"));
                    }
                }
            }
            changed = subscription.changed(), if !unavailable => match changed {
                Ok(()) => {
                    if let Err(error) = refresh_exclusions(&database,&mut coordinator).await {
                        unavailable = true;
                        next = Next::Reconnect;
                        report.failure_detail.get_or_insert_with(|| format!("{error:#}"));
                    } else {
                        wake = true;
                    }
                }
                Err(error) => {
                    unavailable = true;
                    next = Next::Reconnect;
                    report.failure_detail.get_or_insert_with(|| format!("{error:#}"));
                }
            },
            ready = repairs.join_next(), if !repairs.is_empty() => {
                let (respond, result) = ready.expect("repair exists").context("judge repair preparation stopped")?;
                match result {
                    Ok(ReadyRepair::Complete(reply)) => { let _ = respond.send(reply); }
                    Ok(ReadyRepair::Answered { saved, reviewed }) => {
                        lifecycle::answer_received(&mut report, &saved, reviewed);
                        let _ = respond.send(Reply::Answered(Box::new(saved.updated)));
                    }
                    Ok(ReadyRepair::Attempt { guard, snapshot, review, discussion, preparation }) => {
                        let mut entry = Entry::first(&snapshot);
                        entry.fresh = true;
                        entry.preparation = preparation;
                        entry.discussion = discussion;
                        if respond.is_closed() && review.is_none() { continue; }
                        pending.push_front(Job { guard: Some(guard), snapshot: *snapshot, entry, review: review.map(|review| *review), respond: Some(respond) });
                    }
                    Err(error) => { let _ = respond.send(Reply::Refused(format!("{error:#}"))); }
                }
            }
            request = requests.recv() => {
                if let Some(request) = request {
                    if request.incarnation != incarnation || refreshing {
                        let _ = request.respond.send(Reply::Refused("The judge configuration changed. Reopen the command.".into()));
                    } else {
                        prepare(&mut repairs, &settings, &state, request);
                    }
                }
            }
        }
    }
    if refreshing {
        next = Next::Reload;
    } else if report.selected == 0 && matches!(next, Next::Scan) && session.ready.is_empty() {
        next = Next::WorkEvent;
    }
    if report.selected == 0 && !unavailable && !coordinator.cycle().exhausted().is_empty() {
        report.pending = coordinator.cycle().exhausted().len();
        report.block_reason = Some("invalid_judge_reply".into());
        let mut excluded = coordinator
            .cycle()
            .exhausted()
            .iter()
            .map(|(id, (revision, reason))| format!("{id} revision {revision} — {reason}"))
            .collect::<Vec<_>>();
        excluded.sort();
        report.failure_detail = Some(excluded.join("\n"));
    }
    let report = finish(&settings, &state, session, report, &next, unavailable).await;
    Ok((report, next))
}

async fn finish(
    settings: &RuntimeConfig,
    state: &State,
    session: &mut Session,
    mut report: Report,
    next: &Next,
    unavailable: bool,
) -> Report {
    session
        .transcripts
        .flush(&settings.core.database, &mut report)
        .await;
    report.status = match (
        report.selected,
        report.confirmed,
        report.deferred_reviews.is_empty(),
        unavailable,
    ) {
        (0, _, _, false) if report.pending > 0 => "blocked",
        (0, _, true, false) => "idle",
        (selected, confirmed, true, false) if selected == confirmed => "complete",
        (_, 1.., _, _) => "partial",
        _ => "blocked",
    }
    .into();
    if report.status == "complete" {
        report.block_reason = None;
    } else if report.status == "blocked" && report.block_reason.is_none() {
        report.block_reason = Some(
            if unavailable {
                "database_unavailable"
            } else if report.pending > 0 {
                "revision_not_confirmed"
            } else if report.corrected > 0 {
                "review_source_changed"
            } else {
                "review_deferred"
            }
            .into(),
        );
    }
    runner::finish_report(settings, state, report, true, next).await
}

fn retire(
    coordinator: &mut Coordinator<&mut ReviewCycle>,
    running: &[Running],
    retired: &mut HashMap<(Uuid, i64), bool>,
    ticket: &Ticket,
    corrected: bool,
) {
    if coordinator.retire(ticket).is_some() {
        retired.insert(
            (ticket.pin().experience, ticket.pin().source_revision),
            corrected,
        );
        if let Some(job) = running.iter().find(|job| job.ticket == *ticket) {
            let _ = job.stop.send(true);
        }
    }
}
