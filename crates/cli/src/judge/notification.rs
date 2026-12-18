use super::recovery::Next;
use super::{
    config::RuntimeConfig,
    state::{self, DeferredReview, Report, State},
};
use anyhow::Result;
use mimir_notifications::{Event, EventStatus, Notifier};
use uuid::Uuid;

pub(super) fn hold_questions(
    input: &std::path::Path,
    release: bool,
    config: Option<&std::path::Path>,
    directory: Option<&std::path::Path>,
) -> Result<usize> {
    let keys: Vec<String> = serde_json::from_slice(&std::fs::read(input)?)?;
    for key in &keys {
        let parts: Vec<_> = key.split('/').collect();
        anyhow::ensure!(
            matches!(parts.as_slice(),["review",id,revision,"question",question] if Uuid::parse_str(id).is_ok() && revision.parse::<i64>().is_ok_and(|v| v>0) && Uuid::parse_str(question).is_ok()),
            "Expected an exact review question key"
        );
    }
    Notifier::new(
        &super::config::load_email(config)?,
        state::resolve(directory)?,
    )?
    .set_reminder_hold(REVIEW_SOURCE, "review_needs_answer", &keys, !release)?;
    Ok(keys.len())
}

fn mail_detail(detail: &str) -> String {
    detail
        .chars()
        .map(|c| if c.is_control() && c != '\n' { ' ' } else { c })
        .collect()
}

fn review_key(review: &DeferredReview) -> String {
    let key = format!("review/{}/{}", review.id, review.revision);
    match review.repair.as_ref().and_then(|case| case.question_id) {
        Some(question) => format!("{key}/question/{question}"),
        None => key,
    }
}

const REVIEW_SOURCE: &str = "judge-review";
const STARTUP_SOURCE: &str = "judge-startup";

pub(super) fn repair_command(
    settings: &RuntimeConfig,
    state_dir: &std::path::Path,
    review: &DeferredReview,
) -> String {
    repair_command_for(&settings.path, state_dir, review.id, review.revision)
}

pub(super) fn repair_command_for(
    config: &std::path::Path,
    state_dir: &std::path::Path,
    id: Uuid,
    revision: i64,
) -> String {
    format!(
        "mimir judge repair --experience {id} --revision {revision} --config {} --state-dir {}",
        quote(config),
        quote(state_dir)
    )
}

pub(super) fn quote(path: &std::path::Path) -> String {
    format!("'{}'", path.to_string_lossy().replace('\'', "'\\''"))
}

pub(super) fn diagnostic_command(
    config: &std::path::Path,
    state_dir: &std::path::Path,
    id: Uuid,
) -> String {
    format!(
        "mimir judge diagnostics --id {id} --config {} --state-dir {}",
        quote(config),
        quote(state_dir),
    )
}

fn review_failure(
    config: &std::path::Path,
    state_dir: &std::path::Path,
    review: &DeferredReview,
) -> Option<Event> {
    let repair = review.repair.as_ref()?;
    if super::lifecycle::mail(repair.phase()) != super::lifecycle::Mail::Remind {
        return None;
    }
    let command = repair_command_for(config, state_dir, review.id, review.revision);
    let (summary, mut details) = if repair.fresh_retry() {
        ("The judge returned no review to save. No answer is needed.".into(),
         format!("Prepare a draft from the original evidence. Inspect it before saving.\n{command} --retry"))
    } else {
        let action = if repair.dialogue.is_some() {
            "Run this command to read the question and provide your answer:"
        } else {
            "Run this command to open the review, choose a correction, and save it:"
        };
        let mut details = format!(
            "Experience: {}\nSource revision: {}\nProblem: {}\n\n{action}\n{}",
            review.id, review.revision, repair.explanation, command
        );
        if let Some(super::interaction::Message::Question {
            question, context, ..
        }) = &repair.dialogue
        {
            details.push_str(&format!("\n\nQuestion: {question}\nContext: {context}\nThe repair command asks for your answer; you do not need to write a review."));
        }
        (repair.explanation.clone(), details)
    };
    if let Some(id) = repair.diagnostic_id {
        details.push_str(&format!(
            "\nRead the failure explanation: {}",
            diagnostic_command(config, state_dir, id)
        ));
    }
    if repair.diagnostic_id.is_none() && repair.dialogue.is_none() {
        details.push_str(if repair.transcript_pending {
                "\nTranscript publication is pending. Open judge diagnose to inspect the attempt after reconnection."
            } else {
                "\nOpen judge diagnose and use Tab on this case to inspect its attempt history."
            });
    }
    Some(Event {
        source: REVIEW_SOURCE.into(),
        incident_key: review_key(review),
        status: EventStatus::Failure {
            code: match repair.remedy {
                state::Remedy::AnswerQuestion => "review_needs_answer",
                state::Remedy::EditReview
                | state::Remedy::ChooseBackend
                | state::Remedy::RestoreClient
                | state::Remedy::RestoreRead => "review_requires_repair",
            }
            .into(),
            summary,
        },
        details: Some(details),
    })
}

pub(super) fn withdraw_obsolete_request(
    notifier: &Notifier<'_>,
    review: &DeferredReview,
) -> Result<()> {
    if let Some(case) = review
        .repair
        .as_ref()
        .filter(|case| case.obsolete_request())
    {
        let code = if case.remedy == state::Remedy::AnswerQuestion {
            "review_needs_answer"
        } else {
            "review_requires_repair"
        };
        notifier.withdraw_failure(REVIEW_SOURCE, &review_key(review), code)?;
    }
    Ok(())
}

pub(super) fn withdraw_obsolete(
    settings: &RuntimeConfig,
    path: &std::path::Path,
    held: &DeferredReview,
) -> Result<()> {
    let notifier = Notifier::new(&settings.email, path)?;
    if let Some(Event {
        status: EventStatus::Failure { code, .. },
        ..
    }) = review_failure(&settings.path, path, held)
    {
        notifier.withdraw_failure(REVIEW_SOURCE, &review_key(held), &code)?;
    }
    Ok(())
}

pub(super) fn queue_repair(settings: &RuntimeConfig, state: &State, review: &DeferredReview) {
    if let Some(event) = review_failure(&settings.path, state.path(), review) {
        match Notifier::new(&settings.email, state.path()).and_then(|mail| mail.enqueue(&event)) {
            Ok(_) => AVAILABLE.notify_one(),
            Err(error) => eprintln!("Could not queue repair mail for {}: {error:#}", review.id),
        }
    }
}

pub(super) fn review_recovered(
    settings: &RuntimeConfig,
    state_dir: &std::path::Path,
    review: &DeferredReview,
) -> Result<()> {
    Notifier::new(&settings.email, state_dir)?.enqueue(&Event {
        source: REVIEW_SOURCE.into(),
        incident_key: review_key(review),
        status: EventStatus::Recovery,
        details: Some(format!(
            "PostgreSQL confirmed a saved review for experience {} at source revision {}.",
            review.id, review.revision
        )),
    })?;
    AVAILABLE.notify_one();
    Ok(())
}

pub(super) fn question_answered(
    settings: &RuntimeConfig,
    state_dir: &std::path::Path,
    saved: &super::cases::SavedAnswer,
) -> Result<()> {
    answer_recovered(settings, state_dir, saved.review())
}

pub(super) fn answer_recovered(
    settings: &RuntimeConfig,
    state_dir: &std::path::Path,
    held: &DeferredReview,
) -> Result<()> {
    Notifier::new(&settings.email, state_dir)?.enqueue(&Event {
        source: REVIEW_SOURCE.into(), incident_key: review_key(held), status: EventStatus::Recovery,
        details: Some("Your answer is saved. If the review is still pending, open it in mimir judge diagnose to inspect and approve a draft.".into()),
    })?;
    AVAILABLE.notify_one();
    Ok(())
}

pub(super) fn startup_failure(
    config: Option<&std::path::Path>,
    state: &State,
    report: &mut Report,
) -> Result<()> {
    let reason = report.block_reason.as_deref().unwrap_or("startup_failure");
    let explanation = report.failure_detail.as_deref().unwrap_or("");
    let details = format!(
        "{}\n{}",
        mail_detail(explanation),
        super::diagnose::summary(Some(report))
    );
    report.notification = shared_action(config, state.path(), reason, &details)?;
    Ok(())
}

pub(super) fn shared_action(
    config: Option<&std::path::Path>,
    directory: &std::path::Path,
    reason: &str,
    details: &str,
) -> Result<String> {
    let email = super::config::load_email(config)?;
    let notifier = Notifier::new(&email, directory)?;
    let event = Event {
        source: STARTUP_SOURCE.into(),
        incident_key: "startup".into(),
        status: EventStatus::Failure {
            code: reason.into(),
            summary: "The judge cannot start review work.".into(),
        },
        details: Some(mail_detail(details)),
    };
    let outcome = notifier.enqueue(&event)?.as_str().into();
    AVAILABLE.notify_one();
    Ok(outcome)
}

pub(super) fn database_event(
    config: Option<&std::path::Path>,
    directory: &std::path::Path,
    failure: Option<&str>,
) -> Result<()> {
    let email = super::config::load_email(config)?;
    let notifier = Notifier::new(&email, directory)?;
    let (status, details) = match failure {
        Some(reason) => (
            EventStatus::Failure { code: "database_unavailable".into(), summary: "PostgreSQL is unavailable; Mimir is reconnecting automatically.".into() },
            format!("{reason}\n\nMimir retries the connection automatically. If the outage persists, restore PostgreSQL availability or the network route to the configured server. No manual retry command is required."),
        ),
        None => (EventStatus::Recovery, "Mimir successfully read its database-backed review state again. The watcher continues from the stored sources.".into()),
    };
    notifier.enqueue(&Event {
        source: "judge-database".into(),
        incident_key: "connection".into(),
        status,
        details: Some(mail_detail(&details)),
    })?;
    AVAILABLE.notify_one();
    Ok(())
}

/// Translate public judge status into the shared notification API.
pub(super) fn enqueue_batch(
    settings: &RuntimeConfig,
    state: &State,
    report: &mut Report,
    next: &Next,
) -> Result<()> {
    let notifier = Notifier::new(&settings.email, state.path())?;
    let startup = match next {
        Next::Correct { code, action } => Some((
            EventStatus::Failure {
                code: (*code).into(),
                summary: "The judge needs a prerequisite restored before it can review.".into(),
            },
            mail_detail(action),
        )),
        Next::WorkEvent | Next::Scan if report.database_cases => Some((
            EventStatus::Recovery,
            "The judge opened its tool connection and read the review queue.".into(),
        )),
        _ => None,
    };
    let mut outcome = mimir_notifications::Outcome::NotNeeded;
    if let Some((status, details)) = startup {
        outcome = notifier.enqueue(&Event {
            source: STARTUP_SOURCE.into(),
            incident_key: "startup".into(),
            status,
            details: Some(details),
        })?;
    }
    for review in &report.deferred_reviews {
        if let Some(event) = review_failure(&settings.path, state.path(), review) {
            let sent = notifier.enqueue(&event)?;
            if sent != mimir_notifications::Outcome::NotNeeded {
                outcome = sent;
            }
        }
    }
    report.notification = outcome.as_str().into();
    AVAILABLE.notify_one();
    Ok(())
}

static AVAILABLE: tokio::sync::Notify = tokio::sync::Notify::const_new();

#[derive(Default)]
struct DeliveryReporting {
    outcomes: std::collections::BTreeMap<(String, String), mimir_notifications::Outcome>,
    delivery_error: Option<String>,
    schedule_error: Option<String>,
}

impl DeliveryReporting {
    fn changed(
        &mut self,
        source: &str,
        incident: &str,
        outcome: mimir_notifications::Outcome,
    ) -> bool {
        let key = (source.to_owned(), incident.to_owned());
        if matches!(
            outcome,
            mimir_notifications::Outcome::Sent | mimir_notifications::Outcome::NotNeeded
        ) {
            self.outcomes.remove(&key);
            return false;
        }
        self.outcomes.insert(key, outcome) != Some(outcome)
    }
}

fn changed_error(previous: &mut Option<String>, current: String) -> bool {
    if previous.as_ref() == Some(&current) {
        false
    } else {
        *previous = Some(current);
        true
    }
}

pub struct Worker(tokio::task::JoinHandle<()>);
impl Drop for Worker {
    fn drop(&mut self) {
        self.0.abort();
    }
}

async fn wait_until_due(due: Option<u64>) {
    match due {
        Some(timestamp) => {
            let now = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_secs();
            tokio::time::sleep(std::time::Duration::from_secs(
                timestamp.saturating_sub(now),
            ))
            .await;
        }
        None => std::future::pending::<()>().await,
    }
}

// NotificationDelivery.reviewMail distinguishes deferring a still-owned
// incident from withdrawing one that no longer has a matching obligation.
fn reconcile_case(
    pending: &mut std::collections::BTreeMap<String, String>,
    allowed: &mut std::collections::BTreeMap<String, String>,
    key: String,
    disposition: super::cases::Disposition,
    expected: Option<String>,
) {
    use super::cases::Disposition;
    match disposition {
        Disposition::Quiet => {
            pending.remove(&key);
        }
        Disposition::Obsolete => {}
        Disposition::Actionable => {
            if let Some(code) = expected.filter(|code| pending.get(&key) == Some(code)) {
                pending.remove(&key);
                allowed.insert(key, code);
            }
        }
    }
}

#[test]
fn retry_suppresses_delivery_without_authorizing_withdrawal() {
    use super::cases::Disposition::{Actionable, Obsolete, Quiet};
    for (state, expected, send, withdraw) in [
        (Quiet, None, false, false),
        (Quiet, Some("failed"), false, false),
        (Obsolete, Some("failed"), false, true),
        (Actionable, Some("failed"), true, false),
        (Actionable, Some("changed"), false, true),
    ] {
        let mut pending = std::collections::BTreeMap::from([("id".into(), "failed".into())]);
        let mut allowed = std::collections::BTreeMap::new();
        reconcile_case(
            &mut pending,
            &mut allowed,
            "id".into(),
            state,
            expected.map(String::from),
        );
        assert_eq!(pending.contains_key("id"), withdraw);
        assert_eq!(allowed.contains_key("id"), send);
    }
}

async fn verified_reviews(
    config: Option<&std::path::Path>,
    path: &std::path::Path,
    notifier: &Notifier<'_>,
) -> Result<std::collections::BTreeMap<String, String>> {
    // Run on every reconciliation. An unreadable snapshot must not authorize
    // a stale reminder or permanently stop the worker after a transient error.
    if let Some(previous) = state::read(path)? {
        for review in &previous.deferred_reviews {
            withdraw_obsolete_request(notifier, review)?;
        }
    }
    let mut pending = notifier.active_failures(REVIEW_SOURCE)?;
    if pending.is_empty() {
        return Ok(pending);
    }
    let settings = super::config::load(config)?;
    let client = mimir_core::db::connect(&settings.core.database).await?;
    let mut allowed = std::collections::BTreeMap::new();
    for (case, revision, reviewed) in super::cases::list(&client, &None).await? {
        let key = review_key(&case);
        if !pending.contains_key(&key) {
            continue;
        }
        let disposition = super::cases::disposition(&client, &case, revision, reviewed).await?;
        let expected =
            review_failure(&settings.path, path, &case).and_then(|event| match event.status {
                EventStatus::Failure { code, .. } => Some(code),
                _ => None,
            });
        reconcile_case(&mut pending, &mut allowed, key, disposition, expected);
    }
    for (key, code) in pending {
        notifier.withdraw_failure(REVIEW_SOURCE, &key, &code)?;
    }
    Ok(allowed)
}

pub fn start_worker(
    config: Option<std::path::PathBuf>,
    directory: Option<std::path::PathBuf>,
    check_delivery_repair: bool,
) -> Worker {
    Worker(tokio::spawn(async move {
        let email = match super::config::load_email(config.as_deref()) {
            Ok(email) => email,
            Err(error) => {
                eprintln!(
                    "Mail worker unavailable: {error:#}. Reviews do not depend on mail delivery."
                );
                return;
            }
        };
        if !email.enabled {
            return;
        }
        let path = match state::resolve(directory.as_deref()) {
            Ok(path) => path,
            Err(error) => {
                eprintln!("Mail worker state: {error:#}");
                return;
            }
        };
        let notifier = match Notifier::new(&email, &path) {
            Ok(notifier) => notifier,
            Err(error) => {
                eprintln!("Mail worker unavailable: {error:#}");
                return;
            }
        };
        // Arm file events before inspecting queued messages. This also notices
        // mail queued by a standalone judge process while the watcher is idle.
        if let Err(error) = notifier.pending_ids() {
            eprintln!("Mail outbox unavailable: {error:#}");
            return;
        }
        let mut outbox_events =
            match super::config_events::ConfigEvents::new(&path.join("notification-outbox.json")) {
                Ok(events) => Some(events),
                Err(error) => {
                    eprintln!("Cannot watch the mail outbox: {error:#}");
                    None
                }
            };
        let clock = match email.daily_report_at.as_deref() {
            Some(value) => match chrono::NaiveTime::parse_from_str(value, "%H:%M") {
                Ok(time) => Some(time),
                Err(error) => {
                    eprintln!("Daily statistics unavailable: email.daily_report_at must be a local clock time such as '09:00': {error}. Correct configuration; reviews and alerts continue.");
                    None
                }
            },
            None => {
                eprintln!("Daily statistics unavailable: choose email.daily_report_at in local time, for example '09:00'. No delivery time is assumed. Reviews and alerts continue.");
                None
            }
        };
        let deliver_alerts = async {
            let mut reporting = DeliveryReporting::default();
            let mut check = check_delivery_repair;
            let mut paused = false;
            loop {
                let result = verified_reviews(config.as_deref(), &path, &notifier).await;
                if let Err(error) = &result {
                    if !paused {
                        eprintln!(
                            "Review mail paused until current cases can be checked: {error:#}"
                        );
                    }
                }
                paused = result.is_err();
                let notifier =
                    notifier.verified_failures(REVIEW_SOURCE, result.unwrap_or_default());
                if check && !paused {
                    if let Err(error) = notifier.verify_delivery_repair().await {
                        eprintln!("Cannot verify the corrected mail delivery: {error:#}");
                    }
                    check = false;
                }
                match notifier.retry_pending().await {
                    Ok(outcomes) => {
                        reporting.delivery_error = None;
                        for (source, incident, outcome) in outcomes {
                            if reporting.changed(&source, &incident, outcome) {
                                eprintln!("Mail for {source}/{incident}: {}. Pending deliveries retry at the configured interval; exhausted or authentication failures require attention.", outcome.as_str());
                            }
                        }
                    }
                    Err(error) => {
                        if changed_error(&mut reporting.delivery_error, format!("{error:#}")) {
                            eprintln!("Mail delivery unavailable: {error:#}. Reviews continue. Correct the prerequisite and send SIGHUP to retry.");
                        }
                    }
                }
                let due = match notifier.next_alert_due() {
                    Ok(due) => {
                        reporting.schedule_error = None;
                        due
                    }
                    Err(error) => {
                        if changed_error(&mut reporting.schedule_error, format!("{error:#}")) {
                            eprintln!("Cannot schedule pending mail: {error:#}");
                        }
                        None
                    }
                };
                tokio::select! {
                    _ = wait_until_due(due) => {},
                    _ = tokio::time::sleep(std::time::Duration::from_secs(30)), if paused => {},
                    _ = AVAILABLE.notified() => {},
                    changed = async { match &mut outbox_events { Some(events) => events.changed().await, None => std::future::pending().await } } => {
                        if let Err(error) = changed { eprintln!("Mail outbox events unavailable: {error:#}"); outbox_events = None; }
                    },
                }
            }
        };
        let deliver_statistics = async {
            let Some(clock) = clock else { return };
            loop {
                let retry =
                    match super::digest::tick(config.as_deref(), directory.as_deref(), clock).await
                    {
                        Ok(true) => match notifier.digest_state() {
                            Ok(cursor) => Some(cursor.next_due),
                            Err(error) => {
                                eprintln!("Cannot schedule daily statistics retry: {error:#}");
                                None
                            }
                        },
                        Ok(false) => None,
                        Err(error) => {
                            eprintln!("Daily statistics unavailable: {error:#}. Reviews continue.");
                            None
                        }
                    };
                tokio::select! {
                    _ = wait_until_due(retry) => {},
                    result = super::digest::wait_for_delivery(Some(clock)) => {
                        if let Err(error) = result {
                            eprintln!("Daily delivery scheduling unavailable: {error:#}");
                            return;
                        }
                    }
                }
            }
        };
        // Both tasks are owned by this worker and cancelled with it. A
        // statistics query or its delivery cannot put new alerts on hold.
        tokio::join!(deliver_alerts, deliver_statistics);
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_delivery_problems_are_logged_only_when_the_status_changes() {
        use mimir_notifications::Outcome;
        let mut reporting = DeliveryReporting::default();
        assert!(reporting.changed("judge", "connection", Outcome::RetryPending));
        for _ in 0..1000 {
            assert!(!reporting.changed("judge", "connection", Outcome::RetryPending));
        }
        assert!(reporting.changed("judge", "connection", Outcome::Exhausted));
        assert!(!reporting.changed("judge", "connection", Outcome::Exhausted));
        assert!(!reporting.changed("judge", "connection", Outcome::Sent));
        assert!(reporting.changed("judge", "connection", Outcome::RetryPending));
        assert!(changed_error(
            &mut reporting.delivery_error,
            "Unreadable mail state".into()
        ));
        for _ in 0..1000 {
            assert!(!changed_error(
                &mut reporting.delivery_error,
                "Unreadable mail state".into()
            ));
        }
        reporting.delivery_error = None;
        assert!(changed_error(
            &mut reporting.delivery_error,
            "Unreadable mail state".into()
        ));
    }

    #[test]
    fn obsolete_dialogue_cannot_be_answered_or_mailed() {
        use super::super::interaction::{Audience, Message};
        for recipient in [Audience::Host, Audience::User] {
            let mut case =
                state::RepairCase::new(state::Remedy::AnswerQuestion, "legacy", String::new());
            case.question_id = Some(Uuid::new_v4());
            case.dialogue = Some(Message::Obstacle {
                recipient: recipient.clone(),
                reason: "Evidence available".into(),
                requested_remedy: "Review pending".into(),
            });
            let mut held = DeferredReview {
                id: Uuid::new_v4(),
                revision: 1,
                repair: None,
            };
            for question in [false, true] {
                if question {
                    case.dialogue = Some(Message::Question {
                        recipient: recipient.clone(),
                        need: None,
                        question: "Which source applies?".into(),
                        context: "Conflicting records".into(),
                    });
                }
                let human = question && recipient == Audience::User;
                assert_eq!(case.user_question(), human);
                assert_eq!(case.obsolete_request(), !human);
                held.repair = Some(case.clone());
                assert_eq!(
                    review_failure("config".as_ref(), "state".as_ref(), &held).is_some(),
                    human
                );
            }
        }
    }

    #[test]
    fn only_non_host_missing_reviews_offer_a_draft() {
        let mut case = state::RepairCase::new(state::Remedy::EditReview,
            "The judge delegated a tool action to its host and stopped without submitting a review.",
            String::new());
        case.transcript_pending = true;
        let mut held = DeferredReview {
            id: Uuid::new_v4(),
            revision: 7,
            repair: Some(case),
        };
        let event = |review: &DeferredReview| {
            review_failure("my config".as_ref(), "state".as_ref(), review).unwrap()
        };
        assert!(review_failure("my config".as_ref(), "state".as_ref(), &held).is_none());
        held.repair.as_mut().unwrap().explanation =
            "The judge finished a fresh attempt without a confirmed review.".into();
        let retry = event(&held);
        assert_eq!(retry.incident_key, format!("review/{}/7", held.id));
        assert!(
            matches!(retry.status, EventStatus::Failure {code,summary} if code == "review_requires_repair" && summary.contains("No answer is needed"))
        );
        let notice = retry.details.unwrap();
        assert!(notice.contains("--retry"));
        assert!(notice.contains("Transcript publication is pending"));
        let repair = held.repair.as_mut().unwrap();
        repair.explanation = "Correct the review".into();
        let details = event(&held).details.unwrap();
        assert!(!details.contains("--retry"));
        assert!(!details.contains("awaiting PostgreSQL"));
    }

    #[test]
    fn ordinary_remedy_changes_keep_the_same_incident_and_code() {
        use state::Remedy::*;
        let id = Uuid::new_v4();
        for remedy in [EditReview, ChooseBackend, RestoreClient, RestoreRead] {
            let held = DeferredReview {
                id,
                revision: 7,
                repair: Some(state::RepairCase::new(
                    remedy,
                    "Correct the review",
                    String::new(),
                )),
            };
            let event = review_failure("config".as_ref(), "state".as_ref(), &held).unwrap();
            assert_eq!(event.incident_key, format!("review/{id}/7"));
            assert!(
                matches!(event.status, EventStatus::Failure {code, ..} if code == "review_requires_repair")
            );
        }
    }

    #[test]
    fn question_notifications_have_stable_individual_keys() {
        let mut case = state::RepairCase::new(
            state::Remedy::AnswerQuestion,
            "An answer is needed",
            "Context".into(),
        );
        case.question_id = Some(Uuid::new_v4());
        let mut held = state::DeferredReview {
            id: Uuid::new_v4(),
            revision: 1,
            repair: Some(case),
        };
        let original = review_key(&held);
        held.repair.as_mut().unwrap().diagnostic_id = Some(Uuid::new_v4());
        assert_eq!(review_key(&held), original);
        held.repair.as_mut().unwrap().question_id = Some(Uuid::new_v4());
        assert_ne!(review_key(&held), original);
    }

    #[tokio::test]
    async fn queued_alerts_retry_while_daily_statistics_wait_for_postgres() {
        use std::os::unix::fs::PermissionsExt;
        use tokio::io::AsyncWriteExt;
        let root = std::env::temp_dir().join(format!("mimir-mail-worker-{}", Uuid::new_v4()));
        std::fs::create_dir(&root).unwrap();
        std::fs::set_permissions(&root, std::fs::Permissions::from_mode(0o700)).unwrap();
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let postgres = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let config_path = root.join("config.toml");
        let state_path = root.join("state");
        std::fs::write(&config_path, format!(
            "config_version=1\n[logging]\ndirectory='{}'\n[database]\nhost='127.0.0.1'\nport={}\ndbname='unused'\nuser='unused'\n[judge]\nmcp_command='/bin/true'\n[llm]\nbackend='command'\nmodel='fixture'\ncommand='/bin/true'\n[email]\nenabled=true\nhost='127.0.0.1'\nport={}\ntls='starttls'\nfrom='mimir@example.test'\nto=['owner@example.test']\nauth='none'\ntimeout_seconds=1\nretry_seconds=1\nmax_attempts=2\ndaily_report_at='00:00'\n",
            root.join("logs").display(), postgres.local_addr().unwrap().port(), listener.local_addr().unwrap().port())).unwrap();
        std::fs::set_permissions(&config_path, std::fs::Permissions::from_mode(0o600)).unwrap();
        let settings = super::super::config::load(Some(&config_path)).unwrap();
        let notifier = Notifier::new(&settings.email, &state_path).unwrap();
        // An unreadable report pauses review alerts. Other mail must still
        // retry, and a subsequent check can proceed once the report recovers.
        std::fs::create_dir_all(&state_path).unwrap();
        std::fs::set_permissions(&state_path, std::fs::Permissions::from_mode(0o700)).unwrap();
        let status = state_path.join("judge-status.json");
        std::fs::write(&status, b"{").unwrap();
        std::fs::set_permissions(&status, std::fs::Permissions::from_mode(0o600)).unwrap();
        assert!(verified_reviews(Some(&config_path), &state_path, &notifier)
            .await
            .is_err());
        let mut worker = start_worker(Some(config_path.clone()), Some(state_path.clone()), false);
        // Accept the statistics connection and deliberately leave its
        // PostgreSQL handshake unanswered while the alerts are queued.
        let (_statistics, _) =
            tokio::time::timeout(std::time::Duration::from_secs(15), postgres.accept())
                .await
                .expect("daily statistics should try to connect")
                .unwrap();
        notifier
            .enqueue(&Event {
                source: "mail-fixture".into(),
                incident_key: "one-message".into(),
                status: EventStatus::Failure {
                    code: "temporary".into(),
                    summary: "Retry fixture".into(),
                },
                details: None,
            })
            .unwrap();
        let mut events = super::super::config_events::ConfigEvents::new(
            &state_path.join("notification-outbox.json"),
        )
        .unwrap();
        let server = tokio::spawn(async move {
            for _ in 0..2 {
                let (mut stream, _) = listener.accept().await.unwrap();
                stream
                    .write_all(b"421 Temporary service outage\r\n")
                    .await
                    .unwrap();
                stream.shutdown().await.unwrap();
            }
        });
        tokio::time::timeout(std::time::Duration::from_secs(15), async {
            server.await.unwrap();
            loop {
                if matches!(notifier.next_alert_due(), Ok(None)) {
                    break;
                }
                events.changed().await.unwrap();
            }
        })
        .await
        .expect("queued mail did not retry automatically and reach its configured attempt limit");
        std::fs::remove_file(status).unwrap();
        assert!(verified_reviews(Some(&config_path), &state_path, &notifier)
            .await
            .unwrap()
            .is_empty());
        assert_eq!(
            notifier.pending_ids().unwrap().len(),
            1,
            "exhaustion must retain the message"
        );
        worker.0.abort();
        let _ = (&mut worker.0).await;
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn diagnostic_control_characters_cannot_prevent_delivery() {
        assert_eq!(mail_detail("line\nfield\tvalue\r"), "line\nfield value ");
    }
}
