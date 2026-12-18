# Which facts belong in a report?

Preserve which observations were selected separately from which were confirmed. A
status view must not infer completion from the length of the selection.

One source is confirmed and a second remains pending. Record both
facts.

Keeping only a batch total cannot identify the work that remains.

An operator looking at an old failure needs the attempt that actually ran. A live
status alone could show the next worker’s timestamps. Inside `Over`, compare the
deferred work record, `FailureDiagnostic` and the event-bearing `Trace`. They answer
respectively what must wait, what went wrong and how the attempt unfolded. None
substitutes for a review acknowledgement.

```agda
{-# OPTIONS --safe #-}
-- In-memory judge state records. Identity is a type parameter, not a claim
-- that UUID generation is injective. Clock/downcast results are explicit input.
module Mimir.JudgeStateRecords where

open import Data.List using (List; [])
open import Data.Maybe using (Maybe; just; nothing; map)
open import Data.Nat using (ℕ)
open import Data.Integer using (ℤ)
open import Data.String using (toList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text)
import Mimir.SourceFailure as Source

clock : Maybe ℕ → ℕ
clock nothing = 0
clock (just seconds) = seconds

module Over (Id : Set) where
  record Deferred : Set where
    constructor deferred
    field identity : Id; revision : ℤ

  record FailureDiagnostic : Set where
    constructor diagnosticValue
    field observedAt : ℕ; experience : Id; tool detail : Text

  newDiagnostic : Maybe ℕ → Id → Text → Text → FailureDiagnostic
  newDiagnostic observed identity tool detail = diagnosticValue (clock observed) identity tool detail

  record Report : Set where
    constructor reportValue
    field
      status : Text
      blockReason : Maybe Text
      diagnostic : Maybe FailureDiagnostic
      failureDetail : Maybe Text
      failureSource : Maybe Source.Failure
      diagnosticsId : Maybe Id
      selectedIds confirmedIds : List Id
      deferredReviews : List Deferred
      notification : Text
      recordedAt : ℕ

  stamp : Maybe ℕ → Report → Report
  stamp observed before = record before { recordedAt = clock observed }

  newReport : Maybe ℕ → Text → Report
  newReport observed status =
    reportValue status nothing nothing nothing nothing nothing [] [] []
      (toList "disabled") (clock observed)

  captureSource : Maybe Source.Failure → Report → Report
  captureSource found before with Report.failureSource before
  ... | just existing = before
  ... | nothing = record before { failureSource = found }

  capturedSourceRetained : ∀ found before existing → Report.failureSource before ≡ just existing →
    captureSource found before ≡ before
  capturedSourceRetained found before existing same rewrite same = refl

  clearNotification : Report → Report
  clearNotification before = record before { notification = [] }

  record Confirmed : Set where
    constructor confirmedValue
    field identity : Id; recordedAt : ℕ

  record Incident : Set where
    constructor incident
    field first : Report; latest : Maybe Report; confirmedReviews : List Confirmed; recoveredAt : Maybe ℕ

  sanitize : Incident → Incident
  sanitize before = record before
    { first = clearNotification (Incident.first before)
    ; latest = map clearNotification (Incident.latest before) }

  sanitizeIdempotent : ∀ before → sanitize (sanitize before) ≡ sanitize before
  sanitizeIdempotent (incident first nothing confirmations recovered) = refl
  sanitizeIdempotent (incident first (just latest) confirmations recovered) = refl

  record Event : Set where
    constructor eventValue
    field
      at : ℕ
      experience : Id
      kind : Text
      tool detail : Maybe Text

  record Trace : Set where
    constructor traceValue
    field
      identity : Id
      startedAt : ℕ
      finishedAt : Maybe ℕ
      status : Text
      blockReason : Maybe Text
      selectedIds : List Id
      events : List Event

  Diagnostics = List Trace
```
