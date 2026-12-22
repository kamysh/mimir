//! Translate durable records into the finite vocabulary of JudgeRevisionPolicy.
//! The transition functions themselves are evaluated by Agda at generation time.
pub(super) use super::lifecycle_table::*;
use super::{
    cases,
    interaction::{Audience, Message},
    state::{DeferredReview, Remedy, RepairCase, Report},
};
use anyhow::Result;
use tokio_postgres::Client;
use uuid::Uuid;

impl RepairCase {
    // Older records used the explanation as a reason code. Decode these
    // strings only here. No interface infers intent from rendered text.
    pub(super) fn reason(&self) -> Reason {
        match self.remedy {
            Remedy::AnswerQuestion => match &self.dialogue {
                Some(Message::Question { recipient: Audience::Host, .. } | Message::Obstacle { .. }) => Reason::Handoff,
                Some(Message::Question { recipient: Audience::User, .. }) if self.question_id.is_some() => Reason::Human,
                None if !self.answers.is_empty() => {
                    if self.question_id.is_some() { Reason::Saved } else { Reason::History }
                }
                _ => Reason::Incomplete,
            },
            Remedy::EditReview if self.dialogue.is_none() => match self.explanation.as_str() {
                "The judge asked the host to execute prose twice. The dispatcher requires a call with a tool name and JSON arguments." |
                "The judge delegated a tool action to its host and stopped without submitting a review." => Reason::Handoff,
                "The judge repeated a finding instead of returning an executable call. No tool name and arguments were supplied for that step." |
                "The judge finished a fresh attempt without submitting a review. Supply or correct the review." |
                "The judge finished a fresh attempt without a confirmed review." => Reason::MissingFinding,
                _ if self.missing_finding => Reason::MissingFinding,
                _ => Reason::Correction,
            },
            Remedy::EditReview => Reason::Correction,
            Remedy::ChooseBackend => Reason::BackendFailure,
            Remedy::RestoreClient => Reason::ClientFailure,
            Remedy::RestoreRead => Reason::ReadFailure,
        }
    }

    /// For rendering a current pending case. Mutation always checks live data.
    pub(super) fn phase(&self) -> Phase {
        restore(Source::Unreviewed, self.reason(), false)
    }

    pub(super) fn awaiting_draft(&self) -> bool {
        self.phase() == Phase::Draft
    }
    #[cfg(test)]
    pub(super) fn released_handoff(&self) -> bool {
        self.reason() == Reason::History
    }
    pub(super) fn user_question(&self) -> bool {
        matches!(
            self.dialogue,
            Some(Message::Question {
                recipient: Audience::User,
                ..
            })
        ) && self.remedy == Remedy::AnswerQuestion
    }
    pub(super) fn obsolete_request(&self) -> bool {
        self.phase() == Phase::Release
    }
    pub(super) fn fresh_retry(&self) -> bool {
        matches!(self.phase(), Phase::Retry | Phase::Release)
    }
}

pub(super) fn source(current: bool, reviewed: bool) -> Source {
    if !current {
        Source::Superseded
    } else if reviewed {
        Source::Complete
    } else {
        Source::Unreviewed
    }
}

pub(super) async fn observe(
    db: &Client,
    held: &DeferredReview,
    revision: i64,
    reviewed: i64,
) -> Result<Phase> {
    let current = source(held.revision == revision, reviewed >= revision);
    let reason = held
        .repair
        .as_ref()
        .map_or(Reason::Incomplete, RepairCase::reason);
    // Read the diagnostic only when it can change the decision.
    let initial = restore(current, reason, false);
    if initial != restore(current, reason, true) && cases::handler_restored(db, held).await? {
        return Ok(restore(current, reason, true));
    }
    Ok(initial)
}

pub(super) fn unheld() -> Phase {
    restore(Source::Unreviewed, Reason::NoCase, false)
}

pub(super) async fn automatic_allowed(
    db: &Client,
    row: &mimir_core::learning::ExperienceState,
) -> Result<bool> {
    let id = row.experience.id;
    let revision = row.revision;
    let live = db.query_opt("SELECT e.reviewed_revision,c.remedy FROM mimir_experiences e
        LEFT JOIN mimir_review_repair_cases c ON c.experience_id=e.id AND c.source_revision=COALESCE(e.queued_revision,e.revision)
        WHERE e.id=$1 AND COALESCE(e.queued_revision,e.revision)=$2 AND e.project=$3 AND e.review_revision=$4",
        &[&id,&revision,&row.experience.project,&row.review_revision]).await?;
    let Some(live) = live else { return Ok(false) };
    let reviewed: i64 = live.try_get(0)?;
    let phase = match live.try_get::<_, Option<serde_json::Value>>(1)? {
        None => restore(source(true, reviewed >= revision), Reason::NoCase, false),
        Some(raw) => {
            observe(
                db,
                &DeferredReview {
                    id,
                    revision,
                    repair: Some(serde_json::from_value(raw)?),
                },
                revision,
                reviewed,
            )
            .await?
        }
    };
    Ok(admit(phase, Request::Background) == Effect::RunAutomatic)
}

pub(super) fn answer_received(report: &mut Report, saved: &cases::SavedAnswer, reviewed: bool) {
    let original = saved.review();
    let before = restore(source(true, reviewed), Reason::Human, false);
    let next = advance(before, Receipt::Answered);
    if let Some(index) = report
        .deferred_reviews
        .iter()
        .position(|old| old == original)
    {
        if visible(next) {
            report.deferred_reviews[index] = saved.updated.clone();
        } else {
            report.deferred_reviews.remove(index);
        }
    }
}

pub(super) fn worker_result(report: &mut Report, item: &Report) {
    for (&id, &revision) in &item.selected_revisions {
        let replacement = item
            .deferred_reviews
            .iter()
            .find(|h| h.id == id && h.revision == revision);
        let receipt = if item.corrected > 0 {
            Receipt::Replaced
        } else if item.confirmed > 0 {
            if replacement.is_some() {
                Receipt::ConfirmedWithQuestion
            } else {
                Receipt::Confirmed
            }
        } else if replacement
            .is_some_and(|h| h.repair.as_ref().is_some_and(RepairCase::user_question))
        {
            Receipt::NewQuestion
        } else {
            Receipt::Unchanged
        };
        receive(report, id, revision, receipt, replacement.cloned());
    }
}

fn receive(
    report: &mut Report,
    id: Uuid,
    revision: i64,
    receipt: Receipt,
    replacement: Option<DeferredReview>,
) {
    let matches = |old: &DeferredReview| old.id == id && old.revision == revision;
    let old = report
        .deferred_reviews
        .iter()
        .find(|old| matches(old))
        .and_then(|old| old.repair.as_ref())
        .map_or_else(unheld, RepairCase::phase);
    let next = match (receipt, replacement.as_ref()) {
        (Receipt::Unchanged, Some(case)) => case
            .repair
            .as_ref()
            .map_or(Phase::InspectOnly, RepairCase::phase),
        _ => advance(old, receipt),
    };
    if !visible(next) || replacement.is_some() {
        report.deferred_reviews.retain(|old| !matches(old));
    }
    if let Some(case) = replacement.filter(|_| visible(next)) {
        report.deferred_reviews.push(case);
    }
}
