# How are all selected observations checked?

Confirm each selected observation against the database. Match identity, project
and source revision. Require the source to be marked reviewed and the decision
revision to have advanced. Record a changed source separately. When readback
fails, restore the read before deciding whether to write again.

**Example.** A model reports success for two observations. The database confirms
one, while the other is still pending. Report one confirmation. Neither the first
success nor the model message can close the other observation.

**Tradeoffs.** Trusting a success message saves a read. A lost reply or an
optimistic claim could then lose work or create duplicates. Readback costs another
request and establishes which observation actually changed.

## Which failures may leave a transcript?

Use both the origin of the material and the final database observation.
A pending row tells us nothing about the material. For example, the same
row can remain pending after a provider outage or a rejected model reply.
Only the provider failure may supply a diagnostic for publication. Exclude
private discussion, rejected content and unattempted selections before
considering readback. An unavailable read delays a permitted publication.

Keeping all failures would simplify support but persist rejected input.
Discarding all failures would remove the evidence needed to diagnose an
outage. A separate decision about origin keeps the two outcomes distinct.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Final classification rereads every originally selected revision, including
-- ones not attempted after an earlier failure. Intermediate controller results
-- cannot replace these reads or remove an unfinished selection.
module Mimir.JudgeBatchReadback where

open import Data.Bool using (Bool; true; false)
open import Data.Bool.ListAction using (all; any)
open import Data.List using (List; []; _∷_; _++_; map; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.String using (toList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Mimir.Text using (Text)
open import Mimir.UUIDGroups using (UUID)
import Mimir.ReviewObservation as O
import Mimir.BatchReport as Batch
import Mimir.JudgeAcknowledgement as Acknowledgement
import Mimir.JudgeStateRecords as Records
import Mimir.Judge as Judge
open import Data.Unit using (⊤; tt)
import Mimir.Effects as Effects
import Mimir.SourceFailure as Source
import Mimir.Validation as Validation

module R = Records.Over UUID

record Failure : Set where
  constructor failure
  field detail : Text; source : Maybe Source.Failure

data Effect : Set where
  getExperience : O.Pin → Effect
  reviewConfirmed : (chosen : O.Pin) → Acknowledgement.Evidence chosen → Effect
  clock : Effect
Reply : Effect → Set
Reply (getExperience chosen) = Failure ⊎ Maybe O.Snapshot
Reply clock = Maybe ℕ
Reply (reviewConfirmed _ _) = ⊤
module E = Effects.Protocol Effect Reply
open E

receipt : (chosen : O.Pin) → Reply (getExperience chosen) → O.Receipt chosen
receipt chosen (inj₁ error) = O.unavailable
receipt chosen (inj₂ observed) = O.observe chosen observed

data TranscriptDisposition : Set where
  discard publish verifyBeforePublishing : TranscriptDisposition

data Material : Set where
  operational rejectedTurn provisional unattempted : Material

transcriptDisposition : Material → Judge.Completion.Receipt → TranscriptDisposition
transcriptDisposition rejectedTurn _ = discard
transcriptDisposition provisional _ = discard
transcriptDisposition unattempted _ = discard
transcriptDisposition operational Judge.Completion.confirmed = discard
transcriptDisposition operational Judge.Completion.corrected = discard
transcriptDisposition operational Judge.Completion.pending = publish
transcriptDisposition operational Judge.Completion.unavailable = verifyBeforePublishing

rejectionNeverPublished : ∀ receiptValue → transcriptDisposition rejectedTurn receiptValue ≡ discard
rejectionNeverPublished _ = refl

publicationRequiresOperationalFailure : ∀ material result →
  transcriptDisposition material result ≡ publish →
  material ≡ operational × result ≡ Judge.Completion.pending
publicationRequiresOperationalFailure operational Judge.Completion.pending refl = refl , refl

confirmedTranscriptIsDiscarded : ∀ {chosen} material (outcome : O.Receipt chosen) →
  Batch.label outcome ≡ Judge.Completion.confirmed →
  transcriptDisposition material (Batch.label outcome) ≡ discard
confirmedTranscriptIsDiscarded operational outcome confirmed rewrite confirmed = refl
confirmedTranscriptIsDiscarded rejectedTurn _ _ = refl
confirmedTranscriptIsDiscarded provisional _ _ = refl
confirmedTranscriptIsDiscarded unattempted _ _ = refl

captureFailure : O.Pin → Failure → R.Report → Script R.Report
captureFailure chosen error before with R.Report.diagnostic before
... | just existing = done (R.captureSource (Failure.source error) before)
... | nothing = ask clock (λ observed → done (record (R.captureSource (Failure.source error) before)
    { diagnostic = just (R.newDiagnostic observed (O.Pin.identity chosen) (toList "get_experience") (Failure.detail error)) }))

readAll : (pins : List O.Pin) → R.Report → Script (Batch.Batch pins × R.Report)
readAll [] before = done (Batch.empty , before)
readAll (chosen ∷ remaining) before = ask (getExperience chosen) (λ reply →
  capture reply >>= λ updated → readAll remaining updated >>= λ { (rest , final) →
    done (Batch.entry (receipt chosen reply) rest , final) })
  where
  capture : Reply (getExperience chosen) → Script R.Report
  capture (inj₁ error) = captureFailure chosen error before
  capture (inj₂ snapshot) with O.observe chosen snapshot
  ... | O.malformed error = captureFailure chosen
      (failure (Validation.Fault.explanation error) nothing) before
  ... | O.found stored valid (O.confirmed acknowledgement) = ask
    (reviewConfirmed chosen (Acknowledgement.evidence stored valid acknowledgement)) (λ _ → done before)
  ... | _ = done before

statusText : Judge.Completion.Status → Text
statusText Judge.Completion.idle = toList "idle"
statusText Judge.Completion.running = toList "running"
statusText Judge.Completion.partial = toList "partial"
statusText Judge.Completion.complete = toList "complete"
statusText Judge.Completion.blocked = toList "blocked"

sourceChanged : List Judge.Completion.Receipt → Bool
sourceChanged receipts with all readable receipts
  where
  readable : Judge.Completion.Receipt → Bool
  readable Judge.Completion.confirmed = true
  readable Judge.Completion.corrected = true
  readable _ = false
... | false = false
... | true = any changed receipts
  where
  changed : Judge.Completion.Receipt → Bool
  changed Judge.Completion.corrected = true
  changed _ = false

reason : Bool → Judge.Completion.Status → List Judge.Completion.Receipt → List O.Deferred → Maybe Text → Maybe Text
reason failed Judge.Completion.complete receipts deferred existing = nothing
reason failed status receipts deferred (just existing) = just existing
reason true status receipts deferred nothing = just (toList "incomplete")
reason false Judge.Completion.idle receipts deferred nothing = nothing
reason false status receipts deferred nothing with sourceChanged receipts
... | true = just (toList "review_source_changed")
... | false with deferred
...   | [] = just (toList "revision_not_confirmed")
...   | _ ∷ _ = just (toList "review_deferred")

report : ∀ {pins} → R.Report → Bool → Batch.Batch pins → List O.Deferred → R.Report
report {pins} before failed observations deferred = record before
  { selectedIds = map O.Pin.identity pins
  ; status = statusText status
  ; deferredReviews = map (λ d → R.deferred (O.Deferred.identity d) (O.Deferred.revision d)) deferred
  ; blockReason = reason failed status (Batch.labels observations) deferred (R.Report.blockReason before) }
  where
  summary = Batch.finish observations deferred
  status = Batch.Report.status summary

-- Only an attempted review can identify a reason to withhold a revision.
-- Readback also covers unattempted selections and cannot create exclusions.
record Readback (deferred : List O.Deferred) : Set where
  constructor checked
  field
    observed : R.Report
    confirmation : Maybe (Acknowledgement.BatchEvidence (R.Report.selectedIds observed))
    sameExclusions : R.Report.deferredReviews observed ≡
      map (λ d → R.deferred (O.Deferred.identity d) (O.Deferred.revision d)) deferred

finish : (pins : List O.Pin) → R.Report → Bool → (deferred : List O.Deferred) →
  Script (Readback deferred)
finish pins before failed deferred = readAll pins before >>= λ { (observations , updated) →
  finishObserved observations updated }
  where
  finishObserved : (observations : Batch.Batch pins) → R.Report → Script (Readback deferred)
  finishObserved observations updated with Batch.Report.status (Batch.finish observations deferred) in status
  ... | Judge.Completion.complete = done (checked (report updated failed observations deferred)
    (just (Acknowledgement.batchEvidence pins refl
      (Batch.completeRequiresEvidenceForEverySelection observations deferred status))) refl)
  ... | _ = done (checked (report updated failed observations deferred) nothing refl)

selectionRetained : ∀ {pins} before failed (observations : Batch.Batch pins) deferred →
  R.Report.selectedIds (report before failed observations deferred) ≡ map O.Pin.identity pins
selectionRetained before failed observations deferred = refl

-- A completed readback replaces an earlier blocking reason, but it does not
-- erase the retained diagnostic or failure detail that explains the attempt.
confirmedReadbackRetainsEvidence : ∀ {pins} before failed (observations : Batch.Batch pins) deferred →
  Batch.Report.status (Batch.finish observations deferred) ≡ Judge.Completion.complete →
  (R.Report.blockReason (report before failed observations deferred) ≡ nothing) ×
  (R.Report.diagnostic (report before failed observations deferred) ≡ R.Report.diagnostic before) ×
  (R.Report.failureDetail (report before failed observations deferred) ≡ R.Report.failureDetail before)
confirmedReadbackRetainsEvidence before failed observations deferred confirmed rewrite confirmed = refl , refl , refl
```
