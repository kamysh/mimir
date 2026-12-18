# When may a worker act on an observation?

Leave unclaimed work in the database when the last slot fills. A waiting backend
must not prevent a correction from withdrawing a worker’s authority.

With the last worker occupied, another pending item stays available
in the database.

Claiming it early can reduce startup time but ties work to a
worker that cannot start.

A slot number answers “where is the work?” It cannot answer “whose reply is this?”
Suppose a slow worker sends a result just after its slot has been reused. Even
checking the experience UUID fails on a retry of the same incident. The price of
accepting asynchronous completions is a generation counter per slot and a separate
number for each submission within an attempt.

The first two lemmas about `replace` explain the choice of a function as a table.
Updating one key yields its new value there and preserves every other lookup. Both
slot reuse and corrections rely on this separation.

```agda
{-# OPTIONS --safe #-}
module Mimir.JudgeCoordinator where

open import Data.Fin using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer using (ℤ; _<_; _<?_)
import Data.Integer.Properties as Integer
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Nat using (ℕ; suc)
open import Data.List using (List)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
import Mimir.ReviewObservation as O
import Mimir.WatchDecisions as Watch
import Mimir.JudgeRevisionPolicy as Policy
import Mimir.PendingSelection as P
open import Mimir.Validation using (Fault)

replace : ∀ {K A : Set} → ((x y : K) → Dec (x ≡ y)) →
  (K → A) → K → A → K → A
replace equal previous key value other with equal key other
... | yes _ = value
... | no _ = previous other

replaceSame : ∀ {K A : Set} equal (previous : K → A) key value →
  replace equal previous key value key ≡ value
replaceSame equal previous key value with equal key key
... | yes _ = refl
... | no unequal = Data.Empty.⊥-elim (unequal refl)

replaceOther : ∀ {K A : Set} equal (previous : K → A) key value other →
  key ≢ other → replace equal previous key value other ≡ previous other
replaceOther equal previous key value other different with equal key other
... | yes same = Data.Empty.⊥-elim (different same)
... | no _ = refl

```

Consider a worker holding revision 4 while the coordinator learns of revision 5. Its
slot is still occupied. It can own an obsolete attempt without being entitled to
publish it. `Owns` compares the ticket with the cell. `Current` consults the source
table instead. Requiring both checks prevents an old result from crossing the
correction boundary.

`Admission` also demands evidence that the snapshot was valid and eligible and that
no cell already owns that source revision. The type `Fin capacity` limits the slot
names. It admits zero capacity, so the application must separately require a
positive configured limit.

```agda
data Phase : Set where
  evaluating ready submitting : ℕ → Phase
  draining : Phase

data PublicationReply : Set where
  typedRefusal : Fault → PublicationReply
  committedReply uncertainReply : PublicationReply

data Cell : Set where
  free : ℕ → Cell
  occupied : ℕ → O.Pin → Phase → Cell

epoch : Cell → ℕ
epoch (free generation) = generation
epoch (occupied generation _ _) = generation

-- The backlog lives in PostgreSQL. A slot represents one admitted attempt,
-- including cancellation and readback until the attempt's resources are settled.
module Pool (capacity : ℕ) where
  Slot = Fin capacity

  record State : Set where
    constructor state
    field
      source : UUID → Maybe ℤ
      cells : Slot → Cell
      cycle : Watch.Cycle

  open State

  initial : State
  initial = state (λ _ → nothing) (λ _ → free 0) Watch.empty

  record Ticket : Set where
    constructor ticket
    field slot : Slot; generation : ℕ; pin : O.Pin

  open Ticket

  Owns : State → Ticket → Phase → Set
  Owns s t phase = cells s (slot t) ≡ occupied (generation t) (pin t) phase

  Current : State → O.Pin → Set
  Current s p = source s (O.Pin.identity p) ≡ just (O.Pin.sourceRevision p)

  SameSource : O.Pin → O.Pin → Set
  SameSource p q = O.Pin.identity p ≡ O.Pin.identity q ×
    O.Pin.sourceRevision p ≡ O.Pin.sourceRevision q

  VacantFor : State → O.Pin → Set
  VacantFor s p = ∀ t phase → Owns s t phase → SameSource p (pin t) → ⊥

  data Advances (new : ℤ) : Maybe ℤ → Set where
    discover : Advances new nothing
    supersede : ∀ {old} → old < new → Advances new (just old)

  record Admission (s : State) (t : Ticket) : Set where
    field
      snapshot : O.Snapshot
      pinMatches : O.pinSnapshot snapshot ≡ pin t
      valid : O.SnapshotValid snapshot
      excluded : List UUID
      eligible : P.Eligible excluded snapshot
      availableThisCycle : Watch.Skipped (cycle s) (pin t) → ⊥
      current : Current s (pin t)
      available : cells s (slot t) ≡ free (generation t)
      unclaimed : VacantFor s (pin t)

  setCell : State → Slot → Cell → State
  setCell s at cell = record s { cells = replace _≟_ (cells s) at cell }

  setSource : State → UUID → ℤ → State
  setSource s id revision =
    record s { source = replace _≟UUID_ (source s) id (just revision) }

  put : State → Ticket → Phase → State
  put s t phase = setCell s (slot t) (occupied (generation t) (pin t) phase)

  wrongGenerationCannotOwn : ∀ s at old new before after phase actual →
    old ≢ new → Owns (put s (ticket at new after) actual) (ticket at old before) phase → ⊥
  wrongGenerationCannotOwn s at old new before after phase actual different owns =
    different (cong epoch (trans (sym owns)
      (replaceSame _≟_ (cells s) at (occupied new after actual))))

  correctionSetsCurrent : ∀ s p revision →
    source (setSource s (O.Pin.identity p) revision) (O.Pin.identity p) ≡ just revision
  correctionSetsCurrent s p revision =
    replaceSame _≟UUID_ (source s) (O.Pin.identity p) (just revision)

  correctionPreservesUnrelatedSource : ∀ s id revision other → id ≢ other →
    source (setSource s id revision) other ≡ source s other
  correctionPreservesUnrelatedSource s id revision other =
    replaceOther _≟UUID_ (source s) id (just revision) other

  supersededCannotBeCurrent : ∀ s p newer → O.Pin.sourceRevision p < newer →
    Current (setSource s (O.Pin.identity p) newer) p → ⊥
  supersededCannotBeCurrent s p newer later current =
    Integer.<-irrefl (sym (unjust (trans (sym (correctionSetsCurrent s p newer)) current))) later
    where
    unjust : ∀ {x y : ℤ} → just x ≡ just y → x ≡ y
    unjust refl = refl

```

Follow a successful result as far as submission. The integer carried by a phase
counts requests sent in this attempt. Reading more evidence preserves that number.
Sending advances it. A refusal for request 1 arriving while request 2 is outstanding
therefore cannot revive request 1.

| Starting point | Event and required evidence | Result |
| --- | --- | --- |
| Free slot | Dispatch with admission evidence | Evaluate with zero submissions |
| Evaluating | Current owner returns a result | Ready for another read or submission |
| Ready | Resume or submit while current | Evaluate again or wait for the numbered write |
| Submitting | Matching refusal with proof of no write | Evaluate again under the same ticket |
| Any occupied phase | Owner retires | Drain outstanding work |
| Draining | Cleanup certified for that ticket | Free the slot with a fresh generation |

```agda
  data Message : Set where
    observed : O.Snapshot → Message
    awakened : Watch.Wake → Message
    retryRequested : O.Pin → Message
    dispatch result resume retire cleaned : Ticket → Message
    submit : Ticket → ℕ → Message
    publicationReply : Ticket → ℕ → PublicationReply → Message

  -- A message offers a transition only when its evidence matches the current
  -- state. A refused completion has no effects and cannot advance a slot.
  -- The service binding must supply this receipt for the exact request.
  -- A typed diagnostic without settled no-write evidence is insufficient.
```

A stopped worker can still have an outstanding publication. Reclaiming
its slot immediately risks attributing that reply to a new occupant.
The host supplies observed joins, pre-write refusals, successful rollbacks
and outstanding requests. `Settled` checks the exact ticket, including
its generation. A timeout is neither a rollback nor a pre-write refusal.
Only the same request and fault may resume that evaluation.

```agda
  open import Data.List using ([])
  open import Data.List.Membership.Propositional using (_∈_)

  data Completion : Set where
    joined : Ticket → Completion
    refusedBeforeCommit : Ticket → ℕ → Fault → Completion
    rolledBack : Ticket → ℕ → Fault → Completion

  record Observations : Set where
    field
      completed : List Completion
      pending : Ticket → List ℕ
      obstacle : Ticket → Maybe Policy.Obstacle
      wakes : List Watch.Wake
      validatedRepairs : List O.Pin

  module Transitions (events : Observations) where
    Settled : Ticket → Set
    Settled t = (joined t ∈ Observations.completed events) × (Observations.pending events t ≡ [])

    data RefusedWithoutWrite (t : Ticket) (request : ℕ) (failure : Fault) : Set where
      beforeWrite : refusedBeforeCommit t request failure ∈ Observations.completed events →
        RefusedWithoutWrite t request failure
      afterRollback : rolledBack t request failure ∈ Observations.completed events →
        RefusedWithoutWrite t request failure

    retiring : State → Ticket → State
    retiring s t = record (put s t draining)
      { cycle = Watch.settle (cycle s) (pin t) (Observations.obstacle events t) }

    waking : State → Watch.Wake → State
    waking s reason = record s { cycle = Watch.wake reason (cycle s) }

    data Step : State → Message → State → Set where
      wakePool : ∀ {s reason} → reason ∈ Observations.wakes events →
        Step s (awakened reason) (waking s reason)
      retryOne : ∀ {s p} → p ∈ Observations.validatedRepairs events → Current s p →
        Step s (retryRequested p) (record s { cycle = Watch.release p (cycle s) })
      observe : ∀ {s row} → O.SnapshotValid row →
        Advances (O.Snapshot.revision row) (source s (P.identity row)) →
        Step s (observed row) (setSource s (P.identity row) (O.Snapshot.revision row))
      begin : ∀ {s t} → Admission s t →
        Step s (dispatch t) (put s t (evaluating 0))
      accept : ∀ {s t sent} → Owns s t (evaluating sent) → Current s (pin t) →
        Step s (result t) (put s t (ready sent))
      continue : ∀ {s t sent} → Owns s t (ready sent) → Current s (pin t) →
        Step s (resume t) (put s t (evaluating sent))
      send : ∀ {s t sent} → Owns s t (ready sent) → Current s (pin t) →
        Step s (submit t (suc sent)) (put s t (submitting (suc sent)))
      correct : ∀ {s t request failure} →
        Owns s t (submitting request) → Current s (pin t) →
        RefusedWithoutWrite t request failure →
        Step s (publicationReply t request (typedRefusal failure)) (put s t (evaluating request))
      stop : ∀ {s t phase} → Owns s t phase →
        Step s (retire t) (retiring s t)
      reclaim : ∀ {s t} → Owns s t draining → Settled t →
        Step s (cleaned t) (setCell s (slot t) (free (suc (generation t))))

```

To read these proofs, ask which constructor could have produced the event. Only
`send` produces a submission, so its currency premise can be recovered by matching
the step. No constructor processes a committed or uncertain publication as a
correction. The empty patterns rule out precisely that route. They do not decide
whether a remote write succeeded.

The scan and the worker can see different moments in the same queue.
Suppose a second scan selected A while A was still running. If the first
attempt exhausts its correction, freeing the slot must not let that
stale selection dispatch A again. `invalidRetirementBlocks` records the
failure, `cleanupKeepsHistory` keeps it across slot reuse and `noImmediateRepeat`
checks the pool at the actual dispatch transition. Capacity and the
scan's exclusion list alone cannot enforce this rule.

The converse matters too. A watcher that skipped every review would
also prevent immediate retries. `skipOrigin` shows that each exclusion
after any transition either existed before it or came from a terminal
invalid reply on the matching ticket. The initial history is empty.
Tracing that evidence backwards through a finite run therefore leads
to an actual refusal. A targeted operator retry cannot add any exclusion
or remove one for a different revision.

The correction itself takes a different route. `observe` changes only the source
table. This permits a correction even with every slot busy, while reserving cleanup
for the owner. Progress still depends on the service actually settling the work and
delivering messages.

```agda
    noImmediateRepeat : ∀ {s t next} → Step s (dispatch t) next →
      Watch.Skipped (cycle s) (pin t) → ⊥
    noImmediateRepeat (begin admission) = Admission.availableThisCycle admission

    invalidRetirementBlocks : ∀ {s t next reason} → Step s (retire t) next →
      Observations.obstacle events t ≡ just (Policy.invalidReply reason) →
      Watch.Skipped (cycle next) (pin t)
    invalidRetirementBlocks {s} {t} (stop ownership) observedFault
      rewrite observedFault = Watch.exhausted refl refl

    data Origin (s : State) (candidate : O.Pin) : Message → Set where
      retained : ∀ {event} → Watch.Skipped (cycle s) candidate → Origin s candidate event
      refused : ∀ {t reason} → Observations.obstacle events t ≡ just (Policy.invalidReply reason) →
        SameSource (pin t) candidate → Origin s candidate (retire t)

    skipOrigin : ∀ {s event next candidate} → Step s event next →
      Watch.Skipped (cycle next) candidate → Origin s candidate event
    skipOrigin (wakePool {reason = Watch.rescan} _) prior = retained prior
    skipOrigin (wakePool {reason = Watch.newWork} _) prior = retained prior
    skipOrigin (wakePool {reason = Watch.configurationChanged} _) ()
    skipOrigin (wakePool {reason = Watch.operatorRetry} _) ()
    skipOrigin (wakePool {reason = Watch.restarted} _) ()
    skipOrigin (retryOne {s} {p} _ _) prior = retained (Watch.releaseAddsNothing p (cycle s) _ prior)
    skipOrigin (observe _ _) prior = retained prior
    skipOrigin (begin _) prior = retained prior
    skipOrigin (accept _ _) prior = retained prior
    skipOrigin (continue _ _) prior = retained prior
    skipOrigin (send _ _) prior = retained prior
    skipOrigin (correct _ _ _) prior = retained prior
    skipOrigin (reclaim _ _) prior = retained prior
    skipOrigin (stop {t = t} _) prior with Observations.obstacle events t in why
    ... | nothing = retained prior
    ... | just (Policy.backendUnavailable _) = retained prior
    ... | just (Policy.oversizedInput _) = retained prior
    ... | just (Policy.modelStopped _ _) = retained prior
    ... | just (Policy.toolStopped _) = retained prior
    ... | just (Policy.noSubmission _) = retained prior
    ... | just (Policy.userDecision _) = retained prior
    ... | just (Policy.questionPending _ _ _) = retained prior
    ... | just (Policy.invalidReply _) with prior
    ...   | Watch.priorSkip old = retained old
    ...   | Watch.exhausted same rev = refused why (same , rev)

    cleanupKeepsHistory : ∀ {s t next} → Step s (cleaned t) next →
      cycle next ≡ cycle s
    cleanupKeepsHistory (reclaim _ _) = refl

    resultRequiresCurrent : ∀ {s t next} → Step s (result t) next → Current s (pin t)
    resultRequiresCurrent (accept _ current) = current

    submissionRequiresCurrent : ∀ {s t request next} → Step s (submit t request) next → Current s (pin t)
    submissionRequiresCurrent (send _ current) = current

    refusalRequiresEvidence : ∀ {s t request failure next} →
      Step s (publicationReply t request (typedRefusal failure)) next →
      Owns s t (submitting request) × (Current s (pin t) × RefusedWithoutWrite t request failure)
    refusalRequiresEvidence (correct owner current refusal) = owner , current , refusal

    refusalResumesSameAttempt : ∀ {s t request failure next} →
      Step s (publicationReply t request (typedRefusal failure)) next →
      Owns next t (evaluating request)
    refusalResumesSameAttempt {s} {t} {request} (correct _ _ _) =
      replaceSame _≟_ (cells s) (slot t) (occupied (generation t) (pin t) (evaluating request))

    previousSubmissionCannotResume : ∀ {s t active received failure next} →
      Owns s t (submitting active) → received ≢ active →
      Step s (publicationReply t received (typedRefusal failure)) next → ⊥
    previousSubmissionCannotResume owner different (correct refusedOwner _ _) =
      different (requestMatches (trans (sym refusedOwner) owner))
      where
      requestMatches : ∀ {epoch p a b} →
        occupied epoch p (submitting a) ≡ occupied epoch p (submitting b) → a ≡ b
      requestMatches refl = refl

    uncertainReplyCannotResume : ∀ {s t request next} →
      Step s (publicationReply t request uncertainReply) next → ⊥
    uncertainReplyCannotResume ()

    committedReplyCannotResume : ∀ {s t request next} →
      Step s (publicationReply t request committedReply) next → ⊥
    committedReplyCannotResume ()

    -- The correction has no prerequisite on the state of any backend slot.
    observeRegardlessOfCapacity : ∀ s row → O.SnapshotValid row →
      Advances (O.Snapshot.revision row) (source s (P.identity row)) →
      Step s (observed row) (setSource s (P.identity row) (O.Snapshot.revision row))
    observeRegardlessOfCapacity s row valid advances = observe valid advances

    observationPreservesAttempts : ∀ {s row next} → Step s (observed row) next →
      cells next ≡ cells s
    observationPreservesAttempts (observe _ _) = refl

    dispatchPreservesOtherSlot : ∀ {s t next} → Step s (dispatch t) next →
      ∀ other → slot t ≢ other → cells next other ≡ cells s other
    dispatchPreservesOtherSlot {s} {t} (begin _) other different =
      replaceOther _≟_ (cells s) (slot t) (occupied (generation t) (pin t) (evaluating 0))
        other different

    fullPoolCannotDispatch : ∀ {s t next} →
      (∀ at generation → cells s at ≢ free generation) → Step s (dispatch t) next → ⊥
    fullPoolCannotDispatch {t = t} full (begin admission) =
      full (slot t) (generation t) (Admission.available admission)

    generationAdvancesOnCleanup : ∀ {s t next} → Step s (cleaned t) next →
      cells next (slot t) ≡ free (suc (generation t))
    generationAdvancesOnCleanup {s} {t} (reclaim _ _) =
      replaceSame _≟_ (cells s) (slot t) (free (suc (generation t)))

    noSecondOwnerForSource : ∀ {s t next other phase} → Step s (dispatch t) next →
      Owns s other phase → SameSource (pin t) (pin other) → ⊥
    noSecondOwnerForSource (begin admission) = Admission.unclaimed admission _ _

    staleResultRefused : ∀ s t newer next →
      O.Pin.sourceRevision (pin t) < newer →
      Step (setSource s (O.Pin.identity (pin t)) newer) (result t) next → ⊥
    staleResultRefused s t newer next later step =
      supersededCannotBeCurrent s (pin t) newer later (resultRequiresCurrent step)

    staleSubmissionRefused : ∀ s t request newer next →
      O.Pin.sourceRevision (pin t) < newer →
      Step (setSource s (O.Pin.identity (pin t)) newer) (submit t request) next → ⊥
    staleSubmissionRefused s t request newer next later step =
      supersededCannotBeCurrent s (pin t) newer later (submissionRequiresCurrent step)

    staleRefusalCannotResume : ∀ s t request failure newer next →
      O.Pin.sourceRevision (pin t) < newer →
      Step (setSource s (O.Pin.identity (pin t)) newer)
        (publicationReply t request (typedRefusal failure)) next → ⊥
    staleRefusalCannotResume s t request failure newer next later (correct _ current _) =
      supersededCannotBeCurrent s (pin t) newer later current

-- After an uncertain publication, a fresh PostgreSQL read is the only source
-- of confirmation. Unavailable or malformed readback never permits replay.
```

After a restart there may be no usable ticket. The durable question is whether this
particular revision still needs review. Replaying every lost reply risks duplicating
a commit. Assuming success loses uncommitted work. `recover` instead consumes a
receipt for the pinned observation. Read `retryRequiresPending` backwards from a
retry decision to the evidence it must have had.

```agda
data Recovery : Set where
  confirmed considerPending scanCurrent noPending verifyRead : Recovery

recover : ∀ {p} → O.Receipt p → Recovery
recover O.unavailable = verifyRead
recover (O.malformed _) = verifyRead
recover (O.found row valid (O.confirmed _)) = confirmed
recover (O.found row valid (O.corrected _ _)) = scanCurrent
recover (O.found row valid (O.pending _ _ _)) with O.Snapshot.reviewedRevision row <? O.Snapshot.revision row
... | yes _ = considerPending
... | no _ = noPending

committedNeedsNoReplay : ∀ p row valid (ack : O.Ack p row) →
  recover (O.found row valid (O.confirmed ack)) ≡ confirmed
committedNeedsNoReplay p row valid evidence = refl

retryRequiresPending : ∀ {p} row valid (seen : O.Observed p row) →
  recover (O.found row valid seen) ≡ considerPending → P.Pending row
retryRequiresPending row valid (O.confirmed _) ()
retryRequiresPending row valid (O.corrected _ _) ()
retryRequiresPending row valid (O.pending _ _ _) outcome
  with O.Snapshot.reviewedRevision row <? O.Snapshot.revision row
... | yes pending = pending
... | no _ with outcome
...   | ()

reviewedSourceIsNeverRetried : ∀ {p} row valid (seen : O.Observed p row) →
  O.Snapshot.reviewedRevision row ≡ O.Snapshot.revision row →
  recover (O.found row valid seen) ≢ considerPending
reviewedSourceIsNeverRetried row valid seen reviewed decision =
  Integer.<-irrefl reviewed (retryRequiresPending row valid seen decision)
```
