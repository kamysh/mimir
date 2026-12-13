use super::recovery::Next;
use super::{
    config::RuntimeConfig,
    state::{self, DeferredReview, Report, State},
};
use anyhow::Result;
use mimir_notifications::{Event, EventStatus, Notifier};
use uuid::Uuid;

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
    format!(
        "mimir judge repair --experience {} --revision {} --config {} --state-dir {}",
        review.id,
        review.revision,
        quote(&settings.path),
        quote(state_dir),
    )
}

fn quote(path: &std::path::Path) -> String {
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
    settings: &RuntimeConfig,
    state_dir: &std::path::Path,
    review: &DeferredReview,
) -> Option<Event> {
    let repair = review.repair.as_ref()?;
    let action = if repair.dialogue.is_some() {
        "Run this command to read the question and provide your answer:"
    } else {
        "Run this command to open the review, choose a correction, and save it:"
    };
    let mut details = format!(
        "Experience: {}\nSource revision: {}\nProblem: {}\n\n{action}\n{}",
        review.id,
        review.revision,
        repair.explanation,
        repair_command(settings, state_dir, review)
    );
    if let Some(message) = &repair.dialogue {
        match message {
            super::interaction::Message::Question { question, context, .. } =>
                details.push_str(&format!("\n\nQuestion: {question}\nContext: {context}\nThe repair command asks for your answer; you do not need to write a review.")),
            super::interaction::Message::Obstacle { reason, requested_remedy, .. } =>
                details.push_str(&format!("\n\nReason: {reason}\nRequested remedy: {requested_remedy}\nThe repair command asks for the information needed to continue.")),
            _ => {}
        }
    }
    if let Some(id) = repair.diagnostic_id {
        details.push_str(&format!(
            "\nRead the failure explanation: {}",
            diagnostic_command(&settings.path, state_dir, id)
        ));
    } else if repair.transcript_pending {
        details.push_str("\nThe transcript is awaiting PostgreSQL. Run the repair command above to find it after reconnection.");
    }
    Some(Event {
        source: REVIEW_SOURCE.into(),
        incident_key: review_key(review),
        status: EventStatus::Failure {
            code: match repair.remedy {
                state::Remedy::EditReview => "review_requires_repair",
                state::Remedy::AnswerQuestion => "review_needs_answer",
                state::Remedy::ChooseBackend => "review_needs_backend",
                state::Remedy::RestoreClient => "review_needs_client",
                state::Remedy::RestoreRead => "review_needs_readback",
            }
            .into(),
            summary: repair.explanation.clone(),
        },
        details: Some(details),
    })
}

pub(super) fn queue_repair(settings: &RuntimeConfig, state: &State, review: &DeferredReview) {
    if let Some(event) = review_failure(settings, state.path(), review) {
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
    Notifier::new(&settings.email, state_dir)?.enqueue(&Event {
        source: REVIEW_SOURCE.into(), incident_key: review_key(saved.review()), status: EventStatus::Recovery,
        details: Some("Your answer to this question is saved. Mimir checks the stored review and starts a fresh attempt when review work remains.".into()),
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
        if let Some(event) = review_failure(settings, state.path(), review) {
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
            if check_delivery_repair {
                if let Err(error) = notifier.verify_delivery_repair().await {
                    eprintln!("Cannot verify the corrected mail delivery: {error:#}");
                }
            }
            loop {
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
        let mut worker = start_worker(Some(config_path), Some(state_path.clone()), false);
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
