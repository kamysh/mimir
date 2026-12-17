# Which facts belong in a report?

Preserve which observations were selected separately from which were confirmed. A
status view must not infer completion from the length of the selection.

Resolve where a review session may read and write. Check the selected
configuration, directory, ownership and file requirements before trusting local
records. Keep a missing record distinct from an unreadable or invalid one. Local
state explains progress and never authorizes publication by itself.

**Example.** An operator opens status after moving a state directory. A missing
report means there is no local snapshot there. It gives no evidence that pending
observations disappeared from the database.

**Tradeoffs.** Using any available file would improve apparent availability but
could mix operators or projects. Explicit checks can require repairing a path and
prevent one session from acting on another session’s state.

## Formal specification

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
