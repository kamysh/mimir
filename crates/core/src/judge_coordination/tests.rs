use super::*;
use crate::learning::{Experience, ObservationSource, Outcome};
use tokio::sync::oneshot;

fn snapshot(id: u128, revision: i64) -> ExperienceState {
    ExperienceState {
        experience: Experience {
            id: Uuid::from_u128(id),
            project: "test".into(),
            context: String::new(),
            action: String::new(),
            outcome: Outcome::Unknown,
            source: ObservationSource::ToolResult,
            evidence: Vec::new(),
            belief_ids: Vec::new(),
            pattern_id: None,
            learning_items: Vec::new(),
            source_records: Vec::new(),
        },
        revision,
        review_revision: 0,
        reviewed_revision: 0,
        candidate_ids: Default::default(),
        item_ids: Default::default(),
    }
}

fn coordinator(capacity: usize) -> Coordinator {
    Coordinator::new(NonZeroUsize::new(capacity).unwrap())
}

fn start(coordinator: &mut Coordinator, row: &ExperienceState) -> Ticket {
    assert!(coordinator.observe(row).unwrap().is_empty());
    coordinator.dispatch(row, &HashSet::new()).unwrap()
}

#[tokio::test]
async fn held_backend_does_not_block_another_review_or_corrected_source() {
    let mut coordinator = coordinator(2);
    let original = start(&mut coordinator, &snapshot(1, 1));

    let (started, running) = oneshot::channel();
    let (release, blocked) = oneshot::channel();
    let held = tokio::spawn({
        let original = original.clone();
        async move {
            started.send(()).unwrap();
            blocked.await.unwrap();
            original
        }
    });
    running.await.unwrap();

    let independent = start(&mut coordinator, &snapshot(2, 1));
    assert!(coordinator.result(&independent));
    assert!(coordinator.submit(&independent).is_some());
    assert_eq!(
        coordinator.retire(&independent),
        Some(Retirement::AwaitPublication)
    );
    assert!(coordinator.cleaned(&independent));

    let corrected = snapshot(1, 2);
    assert_eq!(coordinator.observe(&corrected), Ok(vec![original.clone()]));
    let current = coordinator.dispatch(&corrected, &HashSet::new()).unwrap();
    assert!(coordinator.result(&current));
    assert!(coordinator.submit(&current).is_some());

    release.send(()).unwrap();
    let late = held.await.unwrap();
    assert!(!coordinator.result(&late));
    assert_eq!(coordinator.retire(&late), Some(Retirement::CancelWorker));
    assert!(coordinator.cleaned(&late));
}

#[test]
fn full_pool_accepts_correction_but_reclaims_only_after_cleanup() {
    let mut coordinator = coordinator(1);
    let original_row = snapshot(1, 1);
    let original = start(&mut coordinator, &original_row);
    assert_eq!(
        coordinator.dispatch(&original_row, &HashSet::new()),
        Err(DispatchError::AlreadyOwned)
    );
    assert!(coordinator.result(&original));
    assert!(!coordinator.cleaned(&original));

    let corrected = snapshot(1, 2);
    let excluded = HashSet::new();
    assert_eq!(coordinator.observe(&corrected), Ok(vec![original.clone()]));
    assert_eq!(coordinator.observe(&original_row), Ok(Vec::new()));
    assert_eq!(
        coordinator.dispatch(&original_row, &excluded),
        Err(DispatchError::NotCurrent)
    );
    assert!(coordinator.submit(&original).is_none());
    assert_eq!(
        coordinator.retire(&original),
        Some(Retirement::CancelWorker)
    );
    assert_eq!(
        coordinator.dispatch(&corrected, &excluded),
        Err(DispatchError::AtCapacity)
    );
    assert!(coordinator.cleaned(&original));
    let current = coordinator.dispatch(&corrected, &excluded).unwrap();
    assert!(coordinator.result(&current));
}

#[test]
fn retrying_the_same_revision_rejects_every_message_from_the_previous_attempt() {
    let mut coordinator = coordinator(1);
    let row = snapshot(1, 1);
    let original = start(&mut coordinator, &row);
    assert!(coordinator.result(&original));
    assert!(coordinator.resume(&original));
    assert_eq!(
        coordinator.retire(&original),
        Some(Retirement::CancelWorker)
    );
    assert!(!coordinator.result(&original));
    assert!(coordinator.cleaned(&original));

    let retry = coordinator.dispatch(&row, &HashSet::new()).unwrap();
    assert_ne!(original, retry);
    assert!(!coordinator.result(&original));
    assert!(coordinator.result(&retry));
    assert!(coordinator.submit(&original).is_none());
    assert_eq!(coordinator.retire(&original), None);
    assert!(!coordinator.cleaned(&original));
    assert!(coordinator.submit(&retry).is_some());
}

#[test]
fn correction_allows_an_issued_publication_to_settle_under_its_own_pin() {
    let mut coordinator = coordinator(2);
    let original = start(&mut coordinator, &snapshot(1, 1));
    assert!(coordinator.result(&original));
    assert!(coordinator.submit(&original).is_some());

    let corrected = snapshot(1, 2);
    assert_eq!(coordinator.observe(&corrected), Ok(vec![original.clone()]));
    assert_eq!(
        coordinator.retire(&original),
        Some(Retirement::AwaitPublication)
    );
    let next = coordinator.dispatch(&corrected, &HashSet::new()).unwrap();
    assert_eq!(next.pin().source_revision, 2);
    assert_eq!(
        recover(original.pin(), Some(&corrected)),
        Recovery::ScanCurrent
    );
    assert!(coordinator.cleaned(&original));
    assert!(coordinator.result(&next));
}

fn refusal() -> Fault {
    crate::validation::Refusal::invalid(
        crate::validation::Code::MissingEvidence,
        vec![crate::validation::Segment::Key("evidence".into())],
        "A review needs supporting evidence.",
    )
    .fault
}

#[test]
fn a_matching_refusal_resumes_only_the_outstanding_submission() {
    let mut coordinator = coordinator(1);
    let attempt = start(&mut coordinator, &snapshot(1, 1));
    assert!(coordinator.result(&attempt));
    let first = coordinator.submit(&attempt).unwrap();
    let fault = refusal();
    let reply = || PublicationReply::RefusedWithoutWrite(fault.clone());
    assert_eq!(
        coordinator.publication_reply(&first, reply()),
        Some(fault.clone())
    );
    assert_eq!(coordinator.publication_reply(&first, reply()), None);
    assert!(coordinator.result(&attempt));
    let second = coordinator.submit(&attempt).unwrap();
    assert_ne!(first, second);
    assert_eq!(coordinator.publication_reply(&first, reply()), None);
    assert!(!coordinator.result(&attempt));
    assert_eq!(
        coordinator.publication_reply(&second, reply()),
        Some(fault.clone())
    );
    assert!(coordinator.result(&attempt));
}

#[test]
fn a_refusal_for_a_reclaimed_ticket_cannot_resume_its_replacement() {
    let mut coordinator = coordinator(1);
    let row = snapshot(1, 1);
    let old = start(&mut coordinator, &row);
    assert!(coordinator.result(&old));
    let first = coordinator.submit(&old).unwrap();
    assert_eq!(coordinator.retire(&old), Some(Retirement::AwaitPublication));
    assert!(coordinator.cleaned(&old));

    let next = coordinator.dispatch(&row, &HashSet::new()).unwrap();
    assert!(coordinator.result(&next));
    let replacement = coordinator.submit(&next).unwrap();
    assert_eq!(first.number, replacement.number);
    assert_eq!(
        coordinator.publication_reply(&first, PublicationReply::RefusedWithoutWrite(refusal())),
        None
    );
    assert_eq!(
        coordinator.publication_reply(
            &replacement,
            PublicationReply::RefusedWithoutWrite(refusal())
        ),
        Some(refusal())
    );
}

#[test]
fn a_refusal_for_a_superseded_attempt_cannot_resume_it() {
    let mut coordinator = coordinator(2);
    let old = start(&mut coordinator, &snapshot(1, 1));
    assert!(coordinator.result(&old));
    let submitted = coordinator.submit(&old).unwrap();

    let corrected = snapshot(1, 2);
    coordinator.observe(&corrected).unwrap();
    let next = coordinator.dispatch(&corrected, &HashSet::new()).unwrap();
    assert_eq!(
        coordinator.publication_reply(&submitted, PublicationReply::RefusedWithoutWrite(refusal())),
        None
    );
    assert_eq!(coordinator.retire(&old), Some(Retirement::AwaitPublication));
    assert!(coordinator.result(&next));
}

#[test]
fn neither_uncertainty_nor_a_commit_reply_reopens_an_attempt() {
    for reply in [PublicationReply::Uncertain, PublicationReply::Committed] {
        let mut coordinator = coordinator(1);
        let attempt = start(&mut coordinator, &snapshot(1, 1));
        assert!(coordinator.result(&attempt));
        let submitted = coordinator.submit(&attempt).unwrap();

        assert_eq!(coordinator.publication_reply(&submitted, reply), None);
        assert!(!coordinator.result(&attempt));
        assert!(coordinator.submit(&attempt).is_none());
        assert_eq!(
            coordinator.retire(&attempt),
            Some(Retirement::AwaitPublication)
        );
        assert_eq!(recover(attempt.pin(), None), Recovery::VerifyRead);
    }
}

#[test]
fn restart_classifies_an_uncertain_publication_from_durable_readback() {
    let pending = snapshot(1, 1);
    let pin = Pin::from(&pending);
    assert_eq!(recover(&pin, None), Recovery::VerifyRead);
    assert_eq!(recover(&pin, Some(&pending)), Recovery::ConsiderPending);
    assert_eq!(recover(&pin, Some(&snapshot(1, 2))), Recovery::ScanCurrent);
    assert_eq!(recover(&pin, Some(&snapshot(2, 1))), Recovery::VerifyRead);

    let mut committed = pending.clone();
    committed.reviewed_revision = 1;
    committed.review_revision = 1;
    assert_eq!(recover(&pin, Some(&committed)), Recovery::Confirmed);
    assert_eq!(
        recover(&Pin::from(&committed), Some(&committed)),
        Recovery::NoPending
    );
    let mut restarted = coordinator(1);
    assert!(restarted.observe(&committed).unwrap().is_empty());
    assert_eq!(
        restarted.dispatch(&committed, &HashSet::new()),
        Err(DispatchError::Ineligible)
    );

    committed.reviewed_revision = 2;
    assert_eq!(recover(&pin, Some(&committed)), Recovery::VerifyRead);
    assert_eq!(restarted.observe(&committed), Err(InvalidSnapshot));
    assert_eq!(
        restarted.dispatch(&committed, &HashSet::new()),
        Err(DispatchError::InvalidSnapshot)
    );
}

#[test]
fn dispatch_obeys_repair_exclusions() {
    let mut coordinator = coordinator(1);
    let row = snapshot(1, 1);
    let excluded = HashSet::from([row.experience.id]);
    coordinator.observe(&row).unwrap();
    assert_eq!(
        coordinator.dispatch(&row, &excluded),
        Err(DispatchError::Ineligible)
    );
    assert!(coordinator.dispatch(&row, &HashSet::new()).is_ok());
}

#[test]
fn ten_thousand_experiences_share_a_bounded_worker_pool() {
    const EXPERIENCES: usize = 10_000;
    const WORKERS: usize = 32;
    let mut coordinator = coordinator(WORKERS);
    let excluded = HashSet::new();
    let mut completed = 0;
    for start in (0..EXPERIENCES).step_by(WORKERS) {
        let end = (start + WORKERS).min(EXPERIENCES);
        let attempts: Vec<_> = (start..end)
            .map(|id| {
                let row = snapshot(id as u128, 1);
                coordinator.observe(&row).unwrap();
                coordinator.dispatch(&row, &excluded).unwrap()
            })
            .collect();
        if attempts.len() == WORKERS {
            let pending = snapshot(EXPERIENCES as u128, 1);
            coordinator.observe(&pending).unwrap();
            assert_eq!(
                coordinator.dispatch(&pending, &excluded),
                Err(DispatchError::AtCapacity)
            );
        }
        for attempt in attempts {
            assert!(coordinator.result(&attempt));
            assert!(coordinator.submit(&attempt).is_some());
            assert_eq!(
                coordinator.retire(&attempt),
                Some(Retirement::AwaitPublication)
            );
            assert!(coordinator.cleaned(&attempt));
            completed += 1;
        }
    }
    assert_eq!(completed, EXPERIENCES);
}

#[test]
fn exhausted_revision_cannot_dispatch_from_stale_scan_or_new_batch() {
    let mut cycle = ReviewCycle::default();
    let old = snapshot(1, 1);
    let other = snapshot(2, 1);
    let capacity = NonZeroUsize::new(1).unwrap();
    let mut pool = Coordinator::with_cycle(capacity, &mut cycle);
    pool.observe(&old).unwrap();
    let ticket = pool.dispatch(&old, &HashSet::new()).unwrap();
    assert!(pool.retire_invalid(&ticket, "bad reply".into()).is_some());
    assert!(pool.cleaned(&ticket));
    assert_eq!(
        pool.dispatch(&old, &HashSet::new()),
        Err(DispatchError::Ineligible)
    );
    pool.observe(&other).unwrap();
    let next = pool.dispatch(&other, &HashSet::new()).unwrap();
    assert!(pool.retire_invalid(&ticket, "late".into()).is_none());
    assert!(pool.retire_invalid(&next, "second".into()).is_some());
    assert!(pool.cleaned(&next));

    let mut pool = Coordinator::with_cycle(capacity, &mut cycle);
    pool.observe(&old).unwrap();
    pool.observe(&other).unwrap();
    pool.retry_selected(&other);
    assert_eq!(
        pool.dispatch(&old, &HashSet::new()),
        Err(DispatchError::Ineligible)
    );
    let retried = pool.dispatch(&other, &HashSet::new()).unwrap();
    pool.retire(&retried);
    assert!(pool.cleaned(&retried));
    let corrected = snapshot(1, 2);
    pool.observe(&corrected).unwrap();
    assert!(pool.dispatch(&corrected, &HashSet::new()).is_ok());
}
