//! Reusable, incident-keyed SMTP notifications for Mimir components.
//! A component supplies a short safe summary; the notifier owns delivery state.
pub mod config;
mod oauth;
mod smtp;
mod state;
#[cfg(test)]
mod tests;

use anyhow::{ensure, Result};
use config::{Auth, EmailConfig};
use serde::{Deserialize, Serialize};
use state::StateDir;
use std::{
    collections::BTreeMap,
    future::{Future, Ready},
    path::{Path, PathBuf},
};
use uuid::Uuid;

#[derive(Clone)]
pub struct Event {
    pub source: String,
    pub incident_key: String,
    pub status: EventStatus,
    /// Bounded, component-supplied facts safe to include in email.
    pub details: Option<String>,
}

#[derive(Clone)]
pub enum EventStatus {
    Failure {
        code: String,
        summary: String,
    },
    /// A successful unit of work while the component may still have queued work.
    Progress,
    Recovery,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Disabled,
    NotNeeded,
    Sent,
    RetryPending,
    Exhausted,
    AuthRequired,
    Unavailable,
}

/// Persistent delivery cursor for the daily digest. Dates use ISO local calendar days.
#[derive(Default, Clone, PartialEq, Serialize, Deserialize)]
pub struct DigestState {
    pub through_day: Option<String>,
    #[serde(default)]
    pub next_due: u64,
    #[serde(default)]
    pub last_attempt_failed: bool,
}

pub struct Digest {
    pub through_day: String,
    pub body: String,
}

/// The host which actually sends the email, not the origin of every database row.
pub fn computer_name() -> String {
    let mut bytes = [0u8; 256];
    let result = unsafe { libc::gethostname(bytes.as_mut_ptr().cast(), bytes.len()) };
    if result != 0 {
        return "unknown-host".into();
    }
    let end = bytes
        .iter()
        .position(|byte| *byte == 0)
        .unwrap_or(bytes.len());
    let name = std::str::from_utf8(&bytes[..end]).unwrap_or("");
    if name.is_empty()
        || !name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'-' | b'_'))
    {
        "unknown-host".into()
    } else {
        name.into()
    }
}

impl Outcome {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Disabled => "disabled",
            Self::NotNeeded => "not_needed",
            Self::Sent => "sent",
            Self::RetryPending => "retry_pending",
            Self::Exhausted => "exhausted",
            Self::AuthRequired => "auth_required",
            Self::Unavailable => "unavailable",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum AlertKind {
    Failure,
    Recovery,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum AlertError {
    AuthRequired,
    Unavailable,
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Delivery {
    #[default]
    Pending,
    Exhausted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SendFailure {
    Retryable,
    AuthRequired,
    Unavailable,
}

type NoSender = fn(lettre::Message) -> Ready<std::result::Result<(), SendFailure>>;

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
struct Alert {
    id: String,
    kind: AlertKind,
    source: String,
    code: String,
    summary: String,
    #[serde(default)]
    details: Option<String>,
    #[serde(default)]
    attempts: usize,
    #[serde(default)]
    next_due: u64,
    #[serde(default)]
    delivery: Delivery,
    #[serde(default)]
    last_error: Option<AlertError>,
}

impl Alert {
    fn new(kind: AlertKind, event: &Event, code: &str, summary: &str, now: u64) -> Self {
        Self {
            id: Uuid::new_v4().to_string(),
            kind,
            source: event.source.clone(),
            code: code.into(),
            summary: summary.into(),
            details: event.details.clone(),
            attempts: 0,
            next_due: now,
            delivery: Delivery::Pending,
            last_error: None,
        }
    }
}

#[derive(Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Incident {
    source: String,
    incident_key: String,
    active_code: Option<String>,
    delivered_code: Option<String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    held: bool,
    outbox: Option<Alert>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    reminder: Option<Reminder>,
}

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
struct Reminder {
    started: u64,
    next_due: u64,
    summary: String,
    details: Option<String>,
}

fn next_reminder_after(started: u64, current: u64) -> u64 {
    let elapsed = current.saturating_sub(started);
    let offset = if elapsed < 3600 {
        3600
    } else if elapsed < 8 * 3600 {
        8 * 3600
    } else {
        (elapsed / 86400).saturating_add(1).saturating_mul(86400)
    };
    started.saturating_add(offset)
}

fn queue_reminder(incident: &mut Incident, current: u64) -> bool {
    if incident.held || incident.outbox.is_some() {
        return false;
    }
    let (Some(code), Some(reminder)) = (&incident.active_code, &mut incident.reminder) else {
        return false;
    };
    if current < reminder.next_due {
        return false;
    }
    let event = Event {
        source: incident.source.clone(),
        incident_key: incident.incident_key.clone(),
        status: EventStatus::Failure {
            code: code.clone(),
            summary: format!("Still unresolved: {}", reminder.summary),
        },
        details: reminder.details.clone(),
    };
    incident.outbox = Some(Alert::new(
        AlertKind::Failure,
        &event,
        code,
        &format!("Still unresolved: {}", reminder.summary),
        current,
    ));
    reminder.next_due = next_reminder_after(reminder.started, current);
    true
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Outbox {
    schema_version: u32,
    #[serde(deserialize_with = "read_incidents")]
    incidents: BTreeMap<String, Incident>,
}

// Normalize before verified delivery and reconciliation. Keep the existing
// queued alert and its receipt intact, including any consumed retry budget.
fn read_incidents<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> Result<BTreeMap<String, Incident>, D::Error> {
    let mut map = BTreeMap::<String, Incident>::deserialize(d)?;
    for incident in map.values_mut() {
        if incident.source == "judge-review"
            && matches!(
                incident.active_code.as_deref(),
                Some("review_needs_backend" | "review_needs_client" | "review_needs_readback")
            )
        {
            incident.active_code = Some("review_requires_repair".into());
        }
    }
    Ok(map)
}

impl Default for Outbox {
    fn default() -> Self {
        Self {
            schema_version: 1,
            incidents: BTreeMap::new(),
        }
    }
}

fn token(value: &str) -> bool {
    !value.is_empty()
        && value
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
}

impl Event {
    pub fn validate(&self) -> Result<()> {
        ensure!(token(&self.source), "invalid notification source");
        ensure!(
            !self.incident_key.is_empty() && !self.incident_key.chars().any(char::is_control),
            "invalid notification incident key"
        );
        if let EventStatus::Failure { code, summary } = &self.status {
            ensure!(token(code), "invalid notification code");
            ensure!(
                !summary.trim().is_empty() && !summary.chars().any(char::is_control),
                "invalid notification summary"
            );
        }
        if let Some(details) = &self.details {
            ensure!(
                !details.is_empty()
                    && details
                        .chars()
                        .all(|character| character == '\n' || !character.is_control()),
                "invalid notification details"
            );
        }
        Ok(())
    }

    fn map_key(&self) -> String {
        serde_json::to_string(&(&self.source, &self.incident_key)).expect("string event key")
    }
}

fn reconcile(incident: &mut Incident, event: &Event, now: u64) {
    match &event.status {
        EventStatus::Failure { code, summary } => {
            if incident.active_code.as_deref() != Some(code) {
                incident.held = false;
                incident.active_code = Some(code.clone());
                incident.outbox = Some(Alert::new(AlertKind::Failure, event, code, summary, now));
                incident.reminder = None;
            }
            if let Some(reminder) = &mut incident.reminder {
                // Refresh the advice without changing the delivery receipt or retry budget.
                if let Some(alert) = incident
                    .outbox
                    .as_mut()
                    .filter(|a| a.kind == AlertKind::Failure)
                {
                    if alert.summary == format!("Still unresolved: {}", reminder.summary) {
                        alert.summary = format!("Still unresolved: {summary}");
                    } else {
                        alert.summary.clone_from(summary);
                    }
                    alert.details.clone_from(&event.details);
                }
                reminder.summary.clone_from(summary);
                reminder.details.clone_from(&event.details);
            } else {
                // New incident or legacy state without a schedule anchor.
                incident.reminder = Some(Reminder {
                    started: now,
                    next_due: next_reminder_after(now, now),
                    summary: summary.clone(),
                    details: event.details.clone(),
                });
            }
        }
        EventStatus::Progress => {}
        EventStatus::Recovery => {
            if let Some(code) = incident.active_code.take() {
                incident.held = false;
                incident.outbox = Some(Alert::new(
                    AlertKind::Recovery,
                    event,
                    &code,
                    "Recovered",
                    now,
                ));
                incident.reminder = None;
            }
        }
    }
}

fn outcome(incident: &Incident) -> Outcome {
    match incident.outbox.as_ref() {
        Some(alert) if alert.delivery == Delivery::Exhausted => Outcome::Exhausted,
        Some(alert) => match alert.last_error {
            Some(AlertError::AuthRequired) => Outcome::AuthRequired,
            Some(AlertError::Unavailable) => Outcome::Unavailable,
            None => Outcome::RetryPending,
        },
        None => Outcome::NotNeeded,
    }
}

fn now() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |value| value.as_secs())
}

/// Owns an independent outbox lock; clients do not depend on the judge.
#[derive(Clone)]
pub struct Notifier<'a> {
    verified: Option<(String, std::collections::BTreeMap<String, String>)>,
    config: &'a EmailConfig,
    state_dir: PathBuf,
}

impl<'a> Notifier<'a> {
    pub fn new(config: &'a EmailConfig, state_dir: impl AsRef<Path>) -> Result<Self> {
        config.validate()?;
        let path = state_dir.as_ref();
        ensure!(
            path.is_absolute(),
            "notification state path must be absolute"
        );
        Ok(Self {
            config,
            state_dir: path.to_owned(),
            verified: None,
        })
    }

    pub fn active_failures(
        &self,
        source: &str,
    ) -> Result<std::collections::BTreeMap<String, String>> {
        let state = StateDir::lock(&self.state_dir)?;
        let outbox: Outbox = state.read()?.unwrap_or_default();
        Ok(outbox
            .incidents
            .into_values()
            .filter(|i| i.source == source)
            .filter_map(|i| Some((i.incident_key, i.active_code?)))
            .collect())
    }

    /// Restrict failure delivery to the exact obligations checked by the owner.
    /// Recoveries and other sources remain independently deliverable.
    pub fn verified_failures(
        &self,
        source: &str,
        allowed: std::collections::BTreeMap<String, String>,
    ) -> Self {
        let mut worker = self.clone();
        worker.verified = Some((source.to_owned(), allowed));
        worker
    }

    fn eligible(&self, incident: &Incident) -> bool {
        self.verified.as_ref().is_none_or(|(source, allowed)| {
            incident.source != *source
                || incident.active_code.is_none()
                || allowed.get(&incident.incident_key) == incident.active_code.as_ref()
        })
    }

    pub async fn submit(&self, event: &Event) -> Result<Outcome> {
        self.submit_internal(event, now(), None::<NoSender>).await
    }

    /// Save the complete delivery request, without waiting for SMTP or OAuth.
    /// Only the watcher delivers queued mail. No execution checkpoint is saved.
    pub fn enqueue(&self, event: &Event) -> Result<Outcome> {
        self.queue_at(event, now()).map(|(_, outcome)| outcome)
    }

    /// Withdraw an erroneous obligation silently. A recovery would assert success.
    pub fn withdraw_failure(&self, source: &str, incident_key: &str, code: &str) -> Result<()> {
        let state = StateDir::lock(&self.state_dir)?;
        let Some(mut outbox) = state.read::<Outbox>()? else {
            return Ok(());
        };
        ensure!(
            outbox.schema_version == 1,
            "unsupported notification state version"
        );
        let key = serde_json::to_string(&(source, incident_key))?;
        if outbox
            .incidents
            .get(&key)
            .is_some_and(|incident| incident.active_code.as_deref() == Some(code))
        {
            outbox.incidents.remove(&key);
            state.write(&outbox)?;
        }
        Ok(())
    }

    /// Validate the full selection and commit under one outbox lock.
    pub fn set_reminder_hold(
        &self,
        source: &str,
        code: &str,
        keys: &[String],
        held: bool,
    ) -> Result<()> {
        ensure!(!keys.is_empty(), "No incidents selected");
        let state = StateDir::lock(&self.state_dir)?;
        let mut outbox: Outbox = state.read()?.unwrap_or_default();
        ensure!(
            outbox.schema_version == 1,
            "unsupported notification state version"
        );
        let mut seen = std::collections::BTreeSet::new();
        let mut changed = false;
        for key in keys {
            ensure!(seen.insert(key), "Duplicate incident");
            let map_key = serde_json::to_string(&(source, key))?;
            let Some(incident) = outbox.incidents.get_mut(&map_key) else {
                anyhow::bail!("Incident no longer present")
            };
            ensure!(
                incident.source == source
                    && incident.incident_key == *key
                    && incident.active_code.as_deref() == Some(code),
                "Incident changed"
            );
            changed |= incident.held != held;
            incident.held = held;
        }
        if changed {
            state.write(&outbox)?;
        }
        Ok(())
    }

    pub fn pending_ids(&self) -> Result<std::collections::BTreeSet<String>> {
        let state = StateDir::lock(&self.state_dir)?;
        let outbox: Outbox = state.read()?.unwrap_or_default();
        Ok(outbox
            .incidents
            .values()
            .filter(|incident| !incident.held && self.eligible(incident))
            .filter_map(|incident| incident.outbox.as_ref().map(|alert| alert.id.clone()))
            .collect())
    }

    /// The next configured retry wake, independent of review and queue events.
    pub fn next_delivery_due(&self) -> Result<Option<u64>> {
        self.next_due(true)
    }

    /// Alert-only wake when daily statistics cannot run.
    pub fn next_alert_due(&self) -> Result<Option<u64>> {
        self.next_due(false)
    }

    fn next_due(&self, include_digest: bool) -> Result<Option<u64>> {
        let state = StateDir::lock(&self.state_dir)?;
        let outbox: Outbox = state.read()?.unwrap_or_default();
        let alert_due = outbox
            .incidents
            .values()
            .filter(|incident| !incident.held && self.eligible(incident))
            .filter_map(|incident| incident.outbox.as_ref())
            .filter(|alert| alert.delivery == Delivery::Pending)
            .map(|alert| alert.next_due)
            .chain(
                outbox
                    .incidents
                    .values()
                    .filter(|incident| {
                        !incident.held
                            && self.eligible(incident)
                            && incident.outbox.is_none()
                            && incident.active_code.is_some()
                    })
                    .filter_map(|incident| {
                        incident.reminder.as_ref().map(|reminder| reminder.next_due)
                    }),
            )
            .min();
        if !include_digest {
            return Ok(alert_due);
        }
        let digest: DigestState = state.read_digest()?.unwrap_or_default();
        Ok(alert_due
            .into_iter()
            .chain(digest.last_attempt_failed.then_some(digest.next_due))
            .min())
    }

    fn queue_at(&self, event: &Event, current: u64) -> Result<(String, Outcome)> {
        event.validate()?;
        if !self.config.enabled {
            // A disabled sender must still retire a previously active failure.
            let key = event.map_key();
            if matches!(event.status, EventStatus::Recovery) && self.state_dir.exists() {
                let state = StateDir::lock(&self.state_dir)?;
                if let Some(mut outbox) = state.read::<Outbox>()? {
                    ensure!(
                        outbox.schema_version == 1,
                        "unsupported notification state version"
                    );
                    if outbox.incidents.remove(&key).is_some() {
                        state.write(&outbox)?;
                    }
                }
            }
            return Ok((key, Outcome::Disabled));
        }
        let state = StateDir::lock(&self.state_dir)?;
        let mut outbox: Outbox = state.read()?.unwrap_or_default();
        ensure!(
            outbox.schema_version == 1,
            "unsupported notification state version"
        );
        let key = event.map_key();
        if !matches!(&event.status, EventStatus::Failure { .. })
            && !outbox.incidents.contains_key(&key)
        {
            return Ok((key, Outcome::NotNeeded));
        }
        let incident = outbox
            .incidents
            .entry(key.clone())
            .or_insert_with(|| Incident {
                source: event.source.clone(),
                incident_key: event.incident_key.clone(),
                ..Incident::default()
            });
        let before = incident.clone();
        reconcile(incident, event, current);
        queue_reminder(incident, current);
        let result = outcome(incident);
        if *incident != before {
            state.write(&outbox)?;
        }
        Ok((key, result))
    }

    pub fn digest_state(&self) -> Result<DigestState> {
        let state = StateDir::lock(&self.state_dir)?;
        Ok(state.read_digest()?.unwrap_or_default())
    }

    /// Use the configured retry delay; advance the cursor only on acceptance.
    pub async fn send_digest(&self, digest: &Digest) -> Result<Outcome> {
        self.send_digest_at(digest, now(), None::<NoSender>).await
    }

    async fn send_digest_at<F, Fut>(
        &self,
        digest: &Digest,
        current: u64,
        send_override: Option<F>,
    ) -> Result<Outcome>
    where
        F: FnOnce(lettre::Message) -> Fut,
        Fut: Future<Output = std::result::Result<(), SendFailure>>,
    {
        if !self.config.enabled {
            return Ok(Outcome::Disabled);
        }
        ensure!(
            digest.through_day.len() == 10
                && digest.through_day.bytes().enumerate().all(|(index, byte)| {
                    if index == 4 || index == 7 {
                        byte == b'-'
                    } else {
                        byte.is_ascii_digit()
                    }
                }),
            "invalid digest day"
        );
        let state = StateDir::lock(&self.state_dir)?;
        let mut cursor: DigestState = state.read_digest()?.unwrap_or_default();
        if cursor.through_day.as_deref() >= Some(digest.through_day.as_str()) {
            return Ok(Outcome::NotNeeded);
        }
        if cursor.last_attempt_failed && cursor.next_due > current {
            return Ok(Outcome::RetryPending);
        }
        cursor.next_due = current.saturating_add(self.config.retry_seconds);
        cursor.last_attempt_failed = true;
        state.write_digest(&cursor)?;
        let message = smtp::digest_message(self.config, digest)?;
        drop(state);
        let started = std::time::Instant::now();
        let sent = match send_override {
            Some(send) => send(message).await,
            None => self.send_real(message).await,
        };
        let state = StateDir::lock(&self.state_dir)?;
        let live: DigestState = state.read_digest()?.unwrap_or_default();
        if live != cursor {
            return Ok(Outcome::NotNeeded);
        }
        if sent.is_ok() {
            cursor.through_day = Some(digest.through_day.clone());
            cursor.last_attempt_failed = false;
            state.write_digest(&cursor)?;
            Ok(Outcome::Sent)
        } else {
            cursor.next_due = current
                .saturating_add(started.elapsed().as_secs())
                .saturating_add(self.config.retry_seconds);
            state.write_digest(&cursor)?;
            Ok(Outcome::RetryPending)
        }
    }

    pub async fn retry_pending(&self) -> Result<Vec<(String, String, Outcome)>> {
        if !self.config.enabled {
            return Ok(Vec::new());
        }
        let current = now();
        let pending = self.due_messages(current)?;
        let mut outcomes = Vec::new();
        for (key, source, incident) in pending {
            outcomes.push((
                source,
                incident,
                self.attempt_with(&key, now(), None::<NoSender>).await?,
            ));
        }
        Ok(outcomes)
    }

    fn due_messages(&self, current: u64) -> Result<Vec<(String, String, String)>> {
        let state = StateDir::lock(&self.state_dir)?;
        let mut outbox: Outbox = state.read()?.unwrap_or_default();
        ensure!(
            outbox.schema_version == 1,
            "unsupported notification state version"
        );
        let mut changed = false;
        for incident in outbox.incidents.values_mut() {
            if self.eligible(incident) {
                changed |= queue_reminder(incident, current);
            }
        }
        if changed {
            state.write(&outbox)?;
        }
        Ok(outbox
            .incidents
            .iter()
            .filter(|(_, incident)| {
                !incident.held
                    && self.eligible(incident)
                    && incident.outbox.as_ref().is_some_and(|alert| {
                        alert.delivery == Delivery::Pending && alert.next_due <= current
                    })
            })
            .map(|(key, incident)| {
                (
                    key.clone(),
                    incident.source.clone(),
                    incident.incident_key.clone(),
                )
            })
            .collect())
    }

    /// An operator has corrected delivery settings or requested a check after
    /// restoring the account. Try each stopped message with the same ID. A verification
    /// attempt starts the new budget. Only acceptance clears the message.
    pub async fn verify_delivery_repair(&self) -> Result<()> {
        let stopped = {
            let state = StateDir::lock(&self.state_dir)?;
            let outbox: Outbox = state.read()?.unwrap_or_default();
            outbox
                .incidents
                .into_iter()
                .filter(|(_, incident)| !incident.held)
                .filter_map(|(key, incident)| {
                    incident
                        .outbox
                        .filter(|a| a.delivery == Delivery::Exhausted)
                        .map(|a| (key, a.id))
                })
                .collect::<Vec<_>>()
        };
        for (key, id) in stopped {
            let outcome = self
                .deliver(&key, now(), None::<NoSender>, Some(&id))
                .await?;
            if outcome == Outcome::Exhausted {
                eprintln!("The mail service still cannot accept the saved alert. Check the configured account and SMTP service.");
            }
        }
        Ok(())
    }

    #[cfg(test)]
    async fn submit_with<F, Fut>(&self, event: &Event, current: u64, send: F) -> Result<Outcome>
    where
        F: FnOnce(lettre::Message) -> Fut,
        Fut: Future<Output = std::result::Result<(), SendFailure>>,
    {
        self.submit_internal(event, current, Some(send)).await
    }

    async fn submit_internal<F, Fut>(
        &self,
        event: &Event,
        current: u64,
        send_override: Option<F>,
    ) -> Result<Outcome>
    where
        F: FnOnce(lettre::Message) -> Fut,
        Fut: Future<Output = std::result::Result<(), SendFailure>>,
    {
        let (key, queued) = self.queue_at(event, current)?;
        if matches!(queued, Outcome::Disabled | Outcome::NotNeeded) {
            return Ok(queued);
        }
        self.attempt_with(&key, current, send_override).await
    }

    async fn attempt_with<F, Fut>(
        &self,
        key: &str,
        current: u64,
        send_override: Option<F>,
    ) -> Result<Outcome>
    where
        F: FnOnce(lettre::Message) -> Fut,
        Fut: Future<Output = std::result::Result<(), SendFailure>>,
    {
        self.deliver(key, current, send_override, None).await
    }

    async fn deliver<F, Fut>(
        &self,
        key: &str,
        current: u64,
        send_override: Option<F>,
        stopped_id: Option<&str>,
    ) -> Result<Outcome>
    where
        F: FnOnce(lettre::Message) -> Fut,
        Fut: Future<Output = std::result::Result<(), SendFailure>>,
    {
        // Snapshot the original message, then release the outbox lock before
        // any network work. Review completion can enqueue mail while SMTP stalls.
        let mut oauth = None;
        let original = {
            let state = StateDir::lock(&self.state_dir)?;
            let mut outbox: Outbox = state.read()?.unwrap_or_default();
            let Some(incident) = outbox.incidents.get_mut(key) else {
                return Ok(Outcome::NotNeeded);
            };
            if incident.held || !self.eligible(incident) {
                return Ok(Outcome::NotNeeded);
            }
            let Some(alert) = incident.outbox.as_mut() else {
                return Ok(Outcome::NotNeeded);
            };
            if let Some(id) = stopped_id {
                if alert.delivery != Delivery::Exhausted || alert.id != id {
                    return Ok(outcome(incident));
                }
            } else if alert.delivery == Delivery::Exhausted || alert.next_due > current {
                return Ok(outcome(incident));
            }
            if stopped_id.is_none() && alert.attempts >= self.config.max_attempts {
                alert.delivery = Delivery::Exhausted;
                state.write(&outbox)?;
                return Ok(Outcome::Exhausted);
            }
            if self.config.auth == Some(Auth::Oauth2) && send_override.is_none() {
                match StateDir::lock_oauth(&self.state_dir) {
                    Ok(lock) => oauth = Some(lock),
                    Err(error) => {
                        alert.next_due = current.saturating_add(self.config.retry_seconds);
                        alert.delivery = Delivery::Pending;
                        if stopped_id.is_some() {
                            alert.attempts = 0;
                        }
                        state.write(&outbox)?;
                        return Err(error);
                    }
                }
            }
            if stopped_id.is_some() {
                alert.attempts = 0;
                alert.delivery = Delivery::Pending;
                alert.last_error = None;
            }
            alert.attempts = alert.attempts.saturating_add(1);
            alert.next_due = current
                .saturating_add(self.config.timeout_seconds)
                .saturating_add(self.config.retry_seconds);
            let original = alert.clone();
            state.write(&outbox)?;
            Some(original)
        };
        let Some(original) = original else {
            return Ok(Outcome::NotNeeded);
        };
        let message = smtp::message(self.config, &original)?;
        let started = std::time::Instant::now();
        let sent = match send_override {
            Some(send) => send(message).await,
            None => self.send_owned(message, oauth.as_ref()).await,
        };
        let state = StateDir::lock(&self.state_dir)?;
        let mut outbox: Outbox = state.read()?.unwrap_or_default();
        let Some(incident) = outbox.incidents.get_mut(key) else {
            return Ok(Outcome::NotNeeded);
        };
        if incident
            .outbox
            .as_ref()
            .is_none_or(|alert| alert.id != original.id || alert.attempts != original.attempts)
        {
            return Ok(outcome(incident));
        }
        let result = match sent {
            Ok(()) => {
                incident.delivered_code = match original.kind {
                    AlertKind::Failure => Some(original.code),
                    AlertKind::Recovery => None,
                };
                incident.outbox = None;
                if let Some(reminder) = &mut incident.reminder {
                    reminder.next_due = next_reminder_after(reminder.started, current);
                }
                Outcome::Sent
            }
            Err(failure) => {
                let alert = incident
                    .outbox
                    .as_mut()
                    .expect("original message remains queued");
                alert.next_due = current
                    .saturating_add(started.elapsed().as_secs())
                    .saturating_add(self.config.retry_seconds);
                alert.last_error = match failure {
                    SendFailure::Retryable => None,
                    SendFailure::AuthRequired => Some(AlertError::AuthRequired),
                    SendFailure::Unavailable => Some(AlertError::Unavailable),
                };
                if alert.attempts >= self.config.max_attempts {
                    alert.delivery = Delivery::Exhausted;
                }
                outcome(incident)
            }
        };
        if incident.active_code.is_none()
            && incident.delivered_code.is_none()
            && incident.outbox.is_none()
        {
            outbox.incidents.remove(key);
        }
        state.write(&outbox)?;
        Ok(result)
    }

    async fn send_real(&self, message: lettre::Message) -> std::result::Result<(), SendFailure> {
        let state = if self.config.auth == Some(Auth::Oauth2) {
            Some(StateDir::lock_oauth(&self.state_dir).map_err(|_| SendFailure::Unavailable)?)
        } else {
            None
        };
        self.send_owned(message, state.as_ref()).await
    }

    async fn send_owned(
        &self,
        message: lettre::Message,
        oauth: Option<&StateDir>,
    ) -> std::result::Result<(), SendFailure> {
        let send = async {
            match oauth {
                Some(state) => self.send_real_with(state, message, None, None).await,
                None => smtp::send_with_root(self.config, message, None, None)
                    .await
                    .map_err(|_| SendFailure::Retryable),
            }
        };
        tokio::time::timeout(
            std::time::Duration::from_secs(self.config.timeout_seconds),
            send,
        )
        .await
        .unwrap_or(Err(SendFailure::Retryable))
    }

    async fn send_real_with(
        &self,
        state: &StateDir,
        message: lettre::Message,
        endpoint_override: Option<&str>,
        trusted_root: Option<&[u8]>,
    ) -> std::result::Result<(), SendFailure> {
        if self.config.auth != Some(Auth::Oauth2) {
            return smtp::send_with_root(self.config, message, trusted_root, None)
                .await
                .map_err(|_| SendFailure::Retryable);
        }
        let first = oauth::access_token(self.config, state, now(), false, endpoint_override)
            .await
            .map_err(map_auth_error)?;
        match smtp::send_with_root(
            self.config,
            message.clone(),
            trusted_root,
            Some(&first.value),
        )
        .await
        {
            Ok(()) => Ok(()),
            Err(smtp::SmtpFailure::Retryable) => Err(SendFailure::Retryable),
            Err(smtp::SmtpFailure::AuthRejected) => {
                oauth::invalidate_access(self.config, state).map_err(map_auth_error)?;
                if !first.cached {
                    return Err(SendFailure::AuthRequired);
                }
                let second =
                    oauth::access_token(self.config, state, now(), true, endpoint_override)
                        .await
                        .map_err(map_auth_error)?;
                match smtp::send_with_root(self.config, message, trusted_root, Some(&second.value))
                    .await
                {
                    Ok(()) => Ok(()),
                    Err(smtp::SmtpFailure::AuthRejected) => {
                        oauth::invalidate_access(self.config, state).map_err(map_auth_error)?;
                        Err(SendFailure::AuthRequired)
                    }
                    Err(smtp::SmtpFailure::Retryable) => Err(SendFailure::Retryable),
                }
            }
        }
    }
}

fn map_auth_error(error: oauth::AuthError) -> SendFailure {
    match error {
        oauth::AuthError::Retryable => SendFailure::Retryable,
        oauth::AuthError::NeedsAttention => SendFailure::AuthRequired,
        oauth::AuthError::Storage => SendFailure::Unavailable,
    }
}
