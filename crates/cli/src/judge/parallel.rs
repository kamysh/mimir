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
             JOIN mimir_experiences e ON e.id=c.experience_id AND COALESCE(e.queued_revision,e.revision)=c.source_revision
             WHERE e.id=$1 AND COALESCE(e.queued_revision,e.revision)=$2 AND e.project=$3 AND e.review_revision=$4
               AND e.reviewed_revision < COALESCE(e.queued_revision,e.revision)",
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
        if let Some(response) = job.respond {
            let _ = response.send(Reply::Refused(
                "Dispatch interrupted. Reopen the repair.".into(),
            ));
        } else {
            ready.push_front(job.entry);
        }
    }
}

// Retain ownership until admission succeeds. An error leaves the current
// automatic attempt in front of its peers, including its preparation and pin.
fn retain_on_error<T>(
    ready: &mut VecDeque<Entry>,
    pending: &mut VecDeque<Job>,
    result: Result<T>,
) -> Result<T> {
    result.inspect_err(|_| restore_pending(ready, std::mem::take(pending)))
}

// Keep the job in the queue throughout the eligibility read. This is the
// only point at which an observed job can pass to dispatch.
async fn admit_front(
    ready: &mut VecDeque<Entry>,
    pending: &mut VecDeque<Job>,
    check: impl AsyncFnOnce(&ExperienceState) -> Result<bool>,
) -> Result<Option<Job>> {
    let Some(current) = pending.front() else {
        return Ok(None);
    };
    if current.respond.is_none() {
        let allowed = check(&current.snapshot).await;
        if !retain_on_error(ready, pending, allowed)? {
            pending.pop_front();
            return Ok(None);
        }
    }
    Ok(pending.pop_front())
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
                "SELECT id, COALESCE(queued_revision,revision) AS revision FROM mimir_experiences
                    WHERE id=ANY($1) AND reviewed_revision < COALESCE(queued_revision,revision)",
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
    let workers = NonZeroUsize::from(settings.judge.workers);
    let mut coordinator = Coordinator::with_cycle(workers, &mut session.cycle);
    refresh_exclusions(&database, &mut coordinator).await?;
    client.stop().await;

    let (events, mut replies) = mpsc::channel(workers.get());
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
            if refreshing || running.len() >= workers.get() {
                break;
            }
            let Some(job) = pending.front() else {
                break;
            };
            let id = job.snapshot.experience.id;
            if job.review.is_none() && job.respond.as_ref().is_some_and(oneshot::Sender::is_closed)
            {
                pending.pop_front();
                continue;
            }
            if let Some(guard) = &job.guard {
                if let Err(error) = guard.selection.check_current(&database).await {
                    if let Some(respond) = pending.pop_front().and_then(|job| job.respond) {
                        let _ = respond.send(Reply::Refused(format!("{error:#}")));
                    }
                    continue;
                }
            }
            if job.respond.is_some() {
                if let Some(current) = running.iter().find(|current| {
                    current.ticket.pin().experience == id
                        && current.ticket.pin().source_revision == job.snapshot.revision
                }) {
                    retire(
                        &mut coordinator,
                        &running,
                        &mut retired,
                        &current.ticket,
                        false,
                    );
                    pending.rotate_left(1);
                    continue;
                }
            }
            let observed = coordinator
                .observe(&job.snapshot)
                .map_err(|_| anyhow::anyhow!("invalid source revisions"));
            for old in retain_on_error(&mut session.ready, &mut pending, observed)? {
                retire(&mut coordinator, &running, &mut retired, &old, true);
            }
            let Some(Job {
                guard,
                snapshot,
                entry,
                review,
                respond,
            }) = admit_front(&mut session.ready, &mut pending, async |snapshot| {
                lifecycle::automatic_allowed(&database, snapshot).await
            })
            .await?
            else {
                continue;
            };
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
                    retain_on_error(&mut session.ready, &mut pending, result.expect("task exists").context("judge worker failed to finish"))?;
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
                            let old = retain_on_error(&mut session.ready, &mut pending, coordinator.observe(&snapshot)
                                .map_err(|_| anyhow::anyhow!("invalid corrected source revisions")))?;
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
                let (respond, result) = retain_on_error(&mut session.ready, &mut pending, ready.expect("repair exists").context("judge repair preparation stopped"))?;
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
    restore_pending(&mut session.ready, pending);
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

#[cfg(test)]
fn admission_fixture() -> (VecDeque<Entry>, VecDeque<Job>, oneshot::Receiver<Reply>) {
    use mimir_core::learning::{Experience, Outcome};
    let mut pending = VecDeque::new();
    let mut ready = VecDeque::new();
    for i in 1..=3 {
        let row = ExperienceState {
            experience: Experience {
                id: Uuid::from_u128(i),
                project: "queue".into(),
                context: "test".into(),
                action: "checked result".into(),
                outcome: Outcome::Success,
                evidence: vec!["receipt".into()],
                belief_ids: vec![],
                pattern_id: None,
                proposal: None,
                learning_items: vec![],
            },
            revision: i as i64,
            review_revision: 0,
            reviewed_revision: 0,
            item_ids: Default::default(),
            candidate_ids: Default::default(),
        };
        let entry = Entry::first(&row);
        if i == 3 {
            ready.push_back(entry);
        } else {
            pending.push_back(Job::pending(row, entry));
        }
    }
    pending[0].entry.fresh = true;
    let (tx, rx) = oneshot::channel();
    pending[1].respond = Some(tx);
    let manual = pending.pop_back().unwrap();
    pending.push_back(Job::pending(
        manual.snapshot.clone(),
        Entry::first(&manual.snapshot),
    ));
    pending.push_back(manual);
    (ready, pending, rx)
}

#[cfg(test)]
#[test]
fn judge_workers_bound_concurrent_reviews_until_cleanup() {
    use mimir_core::judge_coordination::DispatchError;
    let (_, pending, _reply) = admission_fixture();
    for (setting, count) in [
        ("", 4),
        ("workers=1", 1),
        ("workers=2", 2),
        ("workers=6", 6),
    ] {
        let config: super::config::JudgeConfig =
            toml::from_str(&format!("batch_size=9\n{setting}")).unwrap();
        let mut pool = Coordinator::new(config.workers.into());
        let excluded = HashSet::new();
        let mut row = pending[0].snapshot.clone();
        let mut tickets = Vec::new();
        for id in 1..=count {
            row.experience.id = Uuid::from_u128(id);
            pool.observe(&row).unwrap();
            tickets.push(pool.dispatch(&row, &excluded).unwrap());
        }
        row.experience.id = Uuid::from_u128(count + 1);
        pool.observe(&row).unwrap();
        assert_eq!(
            pool.dispatch(&row, &excluded).unwrap_err(),
            DispatchError::AtCapacity
        );
        pool.retire(&tickets[0]).unwrap();
        assert_eq!(
            pool.dispatch(&row, &excluded).unwrap_err(),
            DispatchError::AtCapacity
        );
        assert!(pool.cleaned(&tickets[0]));
        pool.dispatch(&row, &excluded).unwrap();
    }
}

#[cfg(test)]
#[test]
fn restores_original_queue_and_pins() {
    let (mut ready, mut pending, rx) = admission_fixture();
    let failed: Result<bool> = Err(anyhow::anyhow!("recheck disconnected"));
    assert!(retain_on_error(&mut ready, &mut pending, failed).is_err());
    assert!(pending.is_empty());
    assert!(matches!(rx.blocking_recv(), Ok(Reply::Refused(_))));
    assert!(ready[0].fresh);
    assert_eq!(
        ready
            .iter()
            .map(|entry| (entry.id.as_u128(), entry.revision))
            .collect::<Vec<_>>(),
        vec![(1, 1), (2, 2), (3, 3)]
    );
}

#[cfg(test)]
#[tokio::test]
async fn admission_await_preserves_ownership_on_disconnect() {
    let (mut ready, mut pending, rx) = admission_fixture();
    let result = admit_front(&mut ready, &mut pending, async |row| {
        assert_eq!(row.experience.id.as_u128(), 1);
        tokio::task::yield_now().await;
        Err(anyhow::anyhow!("eligibility disconnected"))
    })
    .await;
    assert!(result.is_err());
    assert!(pending.is_empty());
    assert!(matches!(rx.await, Ok(Reply::Refused(_))));
    assert!(ready[0].fresh);
    assert_eq!(
        ready
            .iter()
            .map(|entry| (entry.id.as_u128(), entry.revision))
            .collect::<Vec<_>>(),
        vec![(1, 1), (2, 2), (3, 3)]
    );
}

#[cfg(test)]
#[tokio::test]
async fn admission_consumes_only_the_checked_front() {
    let (mut ready, mut pending, _rx) = admission_fixture();
    assert!(admit_front(&mut ready, &mut pending, async |_| Ok(false))
        .await
        .unwrap()
        .is_none());
    let next = admit_front(&mut ready, &mut pending, async |_| Ok(true))
        .await
        .unwrap()
        .unwrap();
    assert_eq!(next.entry.id.as_u128(), 2);
    assert_eq!(ready.len(), 1);
    let manual = admit_front(&mut ready, &mut pending, async |_| {
        panic!("manual request rechecked")
    })
    .await
    .unwrap()
    .unwrap();
    assert!(manual.respond.is_some());
}
