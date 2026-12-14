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
import Mimir.PendingSelection as P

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

data Phase : Set where
  evaluating ready submitting draining : Phase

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

  open State

  initial : State
  initial = state (λ _ → nothing) (λ _ → free 0)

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

  data Message : Set where
    observed : O.Snapshot → Message
    dispatch result resume submit retire cleaned : Ticket → Message

  -- A message offers a transition only when its evidence matches the current
  -- state. A refused completion has no effects and cannot advance a slot.
  module Transitions (Settled : Ticket → Set) where
    data Step : State → Message → State → Set where
      observe : ∀ {s row} → O.SnapshotValid row →
        Advances (O.Snapshot.revision row) (source s (P.identity row)) →
        Step s (observed row) (setSource s (P.identity row) (O.Snapshot.revision row))
      begin : ∀ {s t} → Admission s t →
        Step s (dispatch t) (put s t evaluating)
      accept : ∀ {s t} → Owns s t evaluating → Current s (pin t) →
        Step s (result t) (put s t ready)
      continue : ∀ {s t} → Owns s t ready → Current s (pin t) →
        Step s (resume t) (put s t evaluating)
      send : ∀ {s t} → Owns s t ready → Current s (pin t) →
        Step s (submit t) (put s t submitting)
      stop : ∀ {s t phase} → Owns s t phase →
        Step s (retire t) (put s t draining)
      reclaim : ∀ {s t} → Owns s t draining → Settled t →
        Step s (cleaned t) (setCell s (slot t) (free (suc (generation t))))

    resultRequiresCurrent : ∀ {s t next} → Step s (result t) next → Current s (pin t)
    resultRequiresCurrent (accept _ current) = current

    submissionRequiresCurrent : ∀ {s t next} → Step s (submit t) next → Current s (pin t)
    submissionRequiresCurrent (send _ current) = current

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
      replaceOther _≟_ (cells s) (slot t) (occupied (generation t) (pin t) evaluating)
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

  staleResultRefused : ∀ {Settled} s t newer next →
    O.Pin.sourceRevision (pin t) < newer →
    Transitions.Step Settled (setSource s (O.Pin.identity (pin t)) newer) (result t) next → ⊥
  staleResultRefused {Settled} s t newer next later step =
    supersededCannotBeCurrent s (pin t) newer later
      (Transitions.resultRequiresCurrent Settled step)

  staleSubmissionRefused : ∀ {Settled} s t newer next →
    O.Pin.sourceRevision (pin t) < newer →
    Transitions.Step Settled (setSource s (O.Pin.identity (pin t)) newer) (submit t) next → ⊥
  staleSubmissionRefused {Settled} s t newer next later step =
    supersededCannotBeCurrent s (pin t) newer later
      (Transitions.submissionRequiresCurrent Settled step)

-- After an uncertain publication, a fresh PostgreSQL read is the only source
-- of confirmation. Unavailable or malformed readback never permits replay.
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
