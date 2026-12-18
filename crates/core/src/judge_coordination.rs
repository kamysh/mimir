//! Single-owner review scheduling as specified by `Mimir.JudgeCoordinator`.
//!
//! The async host owns a coordinator and calls these transitions while handling
//! messages. It runs backend and storage effects outside the coordinator.

use crate::{learning::ExperienceState, validation::Fault};
use std::{
    borrow::BorrowMut,
    collections::{HashMap, HashSet},
    num::NonZeroUsize,
};
use uuid::Uuid;

/// The two revision numbers and scope to use for a review request and readback.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pin {
    pub experience: Uuid,
    pub project: String,
    pub source_revision: i64,
    pub review_revision: i64,
}

impl From<&ExperienceState> for Pin {
    fn from(row: &ExperienceState) -> Self {
        Self {
            experience: row.experience.id,
            project: row.experience.project.clone(),
            source_revision: row.revision,
            review_revision: row.review_revision,
        }
    }
}

/// The identity of one attempt within the owning coordinator's lifetime.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ticket {
    slot: usize,
    generation: u64,
    pin: Pin,
}

impl Ticket {
    pub fn pin(&self) -> &Pin {
        &self.pin
    }
}

/// Correlates a publication reply with a specific submission within an attempt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Submission {
    ticket: Ticket,
    number: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub enum PublicationReply {
    /// The service settled this exact request with a typed refusal and no write.
    RefusedWithoutWrite(Fault),
    Committed,
    Uncertain,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Evaluating(u64),
    Ready(u64),
    Submitting(u64),
    Draining,
}

struct Attempt {
    pin: Pin,
    phase: Phase,
}

#[derive(Default)]
struct Slot {
    generation: u64,
    attempt: Option<Attempt>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidSnapshot;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DispatchError {
    InvalidSnapshot,
    Ineligible,
    NotCurrent,
    AlreadyOwned,
    AtCapacity,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Retirement {
    CancelWorker,
    AwaitPublication,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Recovery {
    Confirmed,
    ConsiderPending,
    ScanCurrent,
    NoPending,
    VerifyRead,
}

/// Invalid responses are local to the watcher session, spanning worker batches.
#[derive(Default)]
pub struct ReviewCycle {
    exhausted: HashMap<Uuid, (i64, String)>,
}

impl ReviewCycle {
    pub fn clear(&mut self) {
        self.exhausted.clear();
    }

    pub fn exhausted(&self) -> &HashMap<Uuid, (i64, String)> {
        &self.exhausted
    }

    pub fn retain_pending(&mut self, pending: &HashMap<Uuid, i64>) {
        self.exhausted
            .retain(|id, (revision, _)| pending.get(id) == Some(revision));
    }
}

pub struct Coordinator<C = ReviewCycle> {
    cycle: C,
    source: HashMap<Uuid, i64>,
    slots: Vec<Slot>,
}

impl Coordinator {
    pub fn new(capacity: NonZeroUsize) -> Self {
        Self::with_cycle(capacity, ReviewCycle::default())
    }
}

impl<C: BorrowMut<ReviewCycle>> Coordinator<C> {
    pub fn with_cycle(capacity: NonZeroUsize, cycle: C) -> Self {
        Self {
            cycle,
            source: HashMap::new(),
            slots: (0..capacity.get()).map(|_| Slot::default()).collect(),
        }
    }

    pub fn cycle(&self) -> &ReviewCycle {
        self.cycle.borrow()
    }

    pub fn retain_pending(&mut self, pending: &HashMap<Uuid, i64>) {
        self.cycle.borrow_mut().retain_pending(pending);
    }

    /// The host validated a repair for this exact pending revision.
    pub fn retry_selected(&mut self, row: &ExperienceState) {
        let id = row.experience.id;
        if self.source.get(&id) == Some(&row.revision)
            && self
                .cycle()
                .exhausted
                .get(&id)
                .is_some_and(|(rev, _)| *rev == row.revision)
        {
            self.cycle.borrow_mut().exhausted.remove(&id);
        }
    }

    /// Record only an owned worker's terminal invalid response, before cleanup.
    pub fn retire_invalid(&mut self, ticket: &Ticket, detail: String) -> Option<Retirement> {
        let retirement = self.retire(ticket)?;
        self.cycle
            .borrow_mut()
            .exhausted
            .insert(ticket.pin.experience, (ticket.pin.source_revision, detail));
        Some(retirement)
    }

    /// Observe a validated database snapshot independently of worker capacity.
    /// Returned tickets must be retired by the host. The newer source revision
    /// already fences off their results while retirement messages are pending.
    pub fn observe(&mut self, row: &ExperienceState) -> Result<Vec<Ticket>, InvalidSnapshot> {
        validate(row)?;
        let id = row.experience.id;
        if self.source.get(&id).is_some_and(|&old| old >= row.revision) {
            return Ok(Vec::new());
        }
        self.source.insert(id, row.revision);
        Ok(self
            .slots
            .iter()
            .enumerate()
            .filter_map(|(slot, cell)| {
                let attempt = cell.attempt.as_ref()?;
                (attempt.pin.experience == id
                    && attempt.pin.source_revision < row.revision
                    && attempt.phase != Phase::Draining)
                    .then(|| Ticket {
                        slot,
                        generation: cell.generation,
                        pin: attempt.pin.clone(),
                    })
            })
            .collect())
    }

    /// Admit a row from the host's bounded, fair scan of PostgreSQL. Exclusions
    /// come from the existing repair policy.
    pub fn dispatch(
        &mut self,
        row: &ExperienceState,
        excluded: &HashSet<Uuid>,
    ) -> Result<Ticket, DispatchError> {
        validate(row).map_err(|_| DispatchError::InvalidSnapshot)?;
        let id = row.experience.id;
        if row.reviewed_revision == row.revision
            || excluded.contains(&id)
            || self
                .cycle()
                .exhausted
                .get(&id)
                .is_some_and(|(rev, _)| *rev == row.revision)
        {
            return Err(DispatchError::Ineligible);
        }
        if self.source.get(&id) != Some(&row.revision) {
            return Err(DispatchError::NotCurrent);
        }
        if self
            .slots
            .iter()
            .filter_map(|cell| cell.attempt.as_ref())
            .any(|attempt| {
                attempt.pin.experience == id && attempt.pin.source_revision == row.revision
            })
        {
            return Err(DispatchError::AlreadyOwned);
        }
        let (slot, cell) = self
            .slots
            .iter_mut()
            .enumerate()
            .find(|(_, cell)| cell.attempt.is_none() && cell.generation < u64::MAX)
            .ok_or(DispatchError::AtCapacity)?;
        let pin = Pin::from(row);
        cell.attempt = Some(Attempt {
            pin: pin.clone(),
            phase: Phase::Evaluating(0),
        });
        Ok(Ticket {
            slot,
            generation: cell.generation,
            pin,
        })
    }

    pub fn result(&mut self, ticket: &Ticket) -> bool {
        let Some(phase) = self.current_phase(ticket) else {
            return false;
        };
        let Phase::Evaluating(sent) = *phase else {
            return false;
        };
        *phase = Phase::Ready(sent);
        true
    }

    /// Resume evaluation after handling a result that did not publish a review.
    pub fn resume(&mut self, ticket: &Ticket) -> bool {
        let Some(phase) = self.current_phase(ticket) else {
            return false;
        };
        let Phase::Ready(sent) = *phase else {
            return false;
        };
        *phase = Phase::Evaluating(sent);
        true
    }

    /// Authorize forwarding a publication. Match the returned receipt to this
    /// token. The database independently checks the source and review revisions.
    pub fn submit(&mut self, ticket: &Ticket) -> Option<Submission> {
        let phase = self.current_phase(ticket)?;
        let Phase::Ready(sent) = *phase else {
            return None;
        };
        let number = sent.checked_add(1)?;
        *phase = Phase::Submitting(number);
        Some(Submission {
            ticket: ticket.clone(),
            number,
        })
    }

    /// Return correction feedback only for the outstanding submission of the
    /// current attempt. The host retains uncertain outcomes for readback.
    pub fn publication_reply(
        &mut self,
        submission: &Submission,
        reply: PublicationReply,
    ) -> Option<Fault> {
        let PublicationReply::RefusedWithoutWrite(fault) = reply else {
            return None;
        };
        let phase = self.current_phase(&submission.ticket)?;
        if *phase != Phase::Submitting(submission.number) {
            return None;
        }
        *phase = Phase::Evaluating(submission.number);
        Some(fault)
    }

    /// Retire obsolete, interrupted, or terminal work. An already-issued write
    /// follows the ordinary settlement and readback path.
    pub fn retire(&mut self, ticket: &Ticket) -> Option<Retirement> {
        let attempt = self.owned(ticket)?.attempt.as_mut()?;
        let effect = match attempt.phase {
            Phase::Evaluating(_) | Phase::Ready(_) => Retirement::CancelWorker,
            Phase::Submitting(_) => Retirement::AwaitPublication,
            Phase::Draining => return None,
        };
        attempt.phase = Phase::Draining;
        Some(effect)
    }

    /// Handle the host's cleanup receipt for the exact attempt. The host sends
    /// this only after joining the worker and settling its outstanding operations.
    pub fn cleaned(&mut self, ticket: &Ticket) -> bool {
        let Some(cell) = self.owned(ticket) else {
            return false;
        };
        if !matches!(
            cell.attempt.as_ref().map(|attempt| attempt.phase),
            Some(Phase::Draining)
        ) {
            return false;
        }
        cell.attempt = None;
        cell.generation += 1;
        true
    }

    fn owned(&mut self, ticket: &Ticket) -> Option<&mut Slot> {
        let cell = self.slots.get_mut(ticket.slot)?;
        let attempt = cell.attempt.as_ref()?;
        (cell.generation == ticket.generation && attempt.pin == ticket.pin).then_some(cell)
    }

    fn current_phase(&mut self, ticket: &Ticket) -> Option<&mut Phase> {
        let pin = ticket.pin();
        if self.source.get(&pin.experience) != Some(&pin.source_revision) {
            return None;
        }
        self.owned(ticket)?
            .attempt
            .as_mut()
            .map(|attempt| &mut attempt.phase)
    }
}

/// Decide what may follow an uncertain submission using fresh readback.
/// Transport failures and malformed reads take the verify-read path.
pub fn recover(pin: &Pin, row: Option<&ExperienceState>) -> Recovery {
    let Some(row) = row else {
        return Recovery::VerifyRead;
    };
    if validate(row).is_err()
        || row.experience.id != pin.experience
        || row.experience.project != pin.project
    {
        return Recovery::VerifyRead;
    }
    if row.revision != pin.source_revision {
        return Recovery::ScanCurrent;
    }
    if row.reviewed_revision < row.revision {
        return Recovery::ConsiderPending;
    }
    if row.review_revision > pin.review_revision {
        Recovery::Confirmed
    } else {
        Recovery::NoPending
    }
}

fn validate(row: &ExperienceState) -> Result<(), InvalidSnapshot> {
    if row.revision < 1
        || row.review_revision < 0
        || !(0..=row.revision).contains(&row.reviewed_revision)
    {
        return Err(InvalidSnapshot);
    }
    Ok(())
}

#[cfg(test)]
mod tests;
