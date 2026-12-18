# Which incident remains active?

Keep an unresolved incident until the relevant recovery condition holds. An idle
observation and a verified recovery answer different questions.

An empty queue after a failed attempt does not establish that the
failed review succeeded.

Clearing on an idle pass keeps the list short but loses
unresolved incidents.

## When only part of a batch succeeds

If A was confirmed and B failed, record the incident and A's completed
selection in the same file update. Once B is confirmed on a later pass, an
idle scan closes the incident. Waiting for A to return to the queue could
keep the incident open forever. Closing on any idle scan would instead
erase failures for work excluded from scheduling. Filter by the original
revision before recording each worker's evidence. In this ledger Id denotes
the pinned identity. An unrelated revision cannot provide its receipt.

Picture a second failure after one member of the original batch recovered. Starting
a new incident would lose that confirmation. Retaining only the first diagnostic
would conceal the new cause. `latest` carries forward the historical facts while
updating what the operator sees.

```agda
{-# OPTIONS --safe #-}
-- Exact incident-write decisions. Idle closes the incident marker without
-- fabricating review confirmations; completed batches use the separate ledger.
module Mimir.JudgeIncident where

open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≟_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.String using (toList)
open import Relation.Nullary using (Dec; yes; no; _×-dec_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)
import Mimir.JudgeStateRecords as Records
import Mimir.JudgeConfirmationLedger as Ledger
import Data.List.Relation.Unary.All as All

module Over (Id : Set) (equal : (x y : Id) → Dec (x ≡ y)) (Evidence : List Id → Set) where
  module R = Records.Over Id
  module L = Ledger.Over Id equal

  Failed : R.Report → Set
  Failed report = R.Report.status report ≡ toList "blocked" ⊎ R.Report.status report ≡ toList "partial"

  fresh : R.Report → R.Incident
  fresh report = R.incident (R.clearNotification report) nothing [] nothing

  latest : R.Report → R.Incident → R.Incident
  latest report before = record before { latest = just (R.clearNotification report) }

  recovered : R.Report → R.Incident → R.Incident
  recovered report before = record before { recoveredAt = just (R.Report.recordedAt report) }

  confirmations : List R.Confirmed → R.Incident → R.Incident
  confirmations after before = record before { confirmedReviews = after }

  Covered : R.Incident → Set
  Covered before = All.All (λ id → L.IDs.Present id (L.identities (R.Incident.confirmedReviews before)))
    (R.Report.selectedIds (R.Incident.first before))

  covered? : ∀ before → Dec (Covered before)
  covered? before = All.all? (λ id → L.IDs.present? id (L.identities (R.Incident.confirmedReviews before)))
    (R.Report.selectedIds (R.Incident.first before))

  data Transition (report : R.Report) : Maybe R.Incident → Maybe R.Incident → Set where
    unchanged : ∀ before → Transition report before nothing
    firstFailure : Failed report → Transition report nothing (just (fresh report))
    nextFailure : ∀ before at → Failed report → R.Incident.recoveredAt before ≡ just at →
      Transition report (just before) (just (fresh report))
    latestFailure : ∀ before → Failed report → R.Incident.recoveredAt before ≡ nothing →
      Transition report (just before) (just (latest report before))
    idleRecovery : ∀ before → R.Report.status report ≡ toList "idle" → R.Incident.recoveredAt before ≡ nothing →
      Covered before → Transition report (just before) (just (recovered report before))
    batchConfirmation : ∀ before after first additions → R.Report.status report ≡ toList "complete" →
      Evidence (R.Report.selectedIds report) → R.Incident.recoveredAt before ≡ nothing →
      L.Updates (R.Report.selectedIds (R.Incident.first before)) (R.Report.recordedAt report)
        (R.Report.selectedIds report) (R.Incident.confirmedReviews before) after (first ∷ additions) →
      Transition report (just before) (just (confirmations after before))

  Result : R.Report → Maybe R.Incident → Set
  Result report before = Σ (Maybe R.Incident) (Transition report before)

  failure : ∀ report before → Failed report → Result report before
  failure report nothing failed = just (fresh report) , firstFailure failed
  failure report (just before) failed with R.Incident.recoveredAt before in observed
  ... | nothing = just (latest report before) , latestFailure before failed observed
  ... | just at = just (fresh report) , nextFailure before at failed observed

  idle : ∀ report before → R.Report.status report ≡ toList "idle" → Result report before
  idle report nothing status = nothing , unchanged nothing
  idle report (just before) status with R.Incident.recoveredAt before in observed
  ... | just at = nothing , unchanged (just before)
  ... | nothing with covered? before
  ...   | yes covered = just (recovered report before) , idleRecovery before status observed covered
  ...   | no _ = nothing , unchanged (just before)

  complete : ∀ report before → R.Report.status report ≡ toList "complete" →
    Maybe (Evidence (R.Report.selectedIds report)) → Result report before
  complete report nothing status evidence = nothing , unchanged nothing
  complete report (just before) status evidence with R.Incident.recoveredAt before in observed
  ... | just at = nothing , unchanged (just before)
  ... | nothing with evidence
  ...   | nothing = nothing , unchanged (just before)
  ...   | just confirmed with L.collect (R.Report.selectedIds (R.Incident.first before)) (R.Report.recordedAt report)
      (R.Report.selectedIds report) (R.Incident.confirmedReviews before)
  ...     | L.result after [] updates = nothing , unchanged (just before)
  ...     | L.result after (first ∷ additions) updates = just (confirmations after before) ,
    batchConfirmation before after first additions status confirmed observed updates

  decide : ∀ report before → Maybe (Evidence (R.Report.selectedIds report)) → Result report before
  decide report before evidence with R.Report.status report ≟Text toList "blocked"
  ... | yes blocked = failure report before (inj₁ blocked)
  ... | no notBlocked with R.Report.status report ≟Text toList "partial"
  ...   | yes partial = failure report before (inj₂ partial)
  ...   | no notPartial with R.Report.status report ≟Text toList "idle"
  ...     | yes idleStatus = idle report before idleStatus
  ...     | no notIdle with R.Report.status report ≟Text toList "complete"
  ...       | yes completeStatus = complete report before completeStatus evidence
  ...       | no other = nothing , unchanged before

  workerReceipts : R.Report → R.Report
  workerReceipts report = record report
    { status = toList "complete" ; selectedIds = R.Report.confirmedIds report }

```

A partial batch cannot speak for an unrelated revision. `onlyConfirmedSelected`
limits the evidence credited to this batch. `idleDoesNotConfirm` prevents a quiet
queue from manufacturing a receipt. Closing an incident and accumulating
confirmations remain separate decisions, as `confirmationsDoNotClose` makes
explicit.

```agda
  settlePartial : ∀ report opened → Evidence (R.Report.confirmedIds report) →
    Result (workerReceipts report) (just opened)
  settlePartial report opened evidence =
    complete (workerReceipts report) (just opened) refl (just evidence)

  onlyConfirmedSelected : ∀ report →
    R.Report.selectedIds (workerReceipts report) ≡ R.Report.confirmedIds report
  onlyConfirmedSelected report = refl

  idleDoesNotConfirm : ∀ report before →
    R.Incident.confirmedReviews (recovered report before) ≡ R.Incident.confirmedReviews before
  idleDoesNotConfirm report before = refl

  latestRetainsFirst : ∀ report before → R.Incident.first (latest report before) ≡ R.Incident.first before
  latestRetainsFirst report before = refl

  latestRetainsConfirmations : ∀ report before →
    R.Incident.confirmedReviews (latest report before) ≡ R.Incident.confirmedReviews before
  latestRetainsConfirmations report before = refl

  confirmationsDoNotClose : ∀ after before →
    R.Incident.recoveredAt (confirmations after before) ≡ R.Incident.recoveredAt before
  confirmationsDoNotClose after before = refl
```
