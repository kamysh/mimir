{-# OPTIONS --safe #-}
-- Incident reconciliation does not deliver mail. It preserves retry state
-- for repeated failure. Failure mail is immediate, reminders follow the
-- approved elapsed schedule, and confirmed recovery cancels that schedule.
module Mimir.NotificationIncident where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _+_; _*_; _∸_; _<ᵇ_)
open import Data.Nat.DivMod using (_div_)
open import Data.Bool using (true; false)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.String using (toList)
open import Data.List using (_++_)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)

data Status : Set where
  failure : Text → Text → Status
  progress recovery : Status

record Event : Set where
  constructor event
  field source incidentKey : Text; status : Status; details : Maybe Text

data Kind : Set where failure recovery : Kind
data Delivery : Set where pending exhausted : Delivery
data LastError : Set where authRequired unavailable : LastError

record Alert : Set where
  constructor alert
  field
    identity : Text
    kind : Kind
    source code summary : Text
    details : Maybe Text
    attempts nextDue : ℕ
    delivery : Delivery
    lastError : Maybe LastError

-- Seconds from the original failure: 1 hour, 8 hours, 24 hours, then daily.
-- This defines the business schedule, not a calendar or timer implementation.
nextReminderAfter : ℕ → ℕ → ℕ
nextReminderAfter started now with (now ∸ started) <ᵇ 3600
... | true = started + 3600
... | false with (now ∸ started) <ᵇ 28800
...   | true = started + 28800
...   | false = started + 86400 * suc ((now ∸ started) div 86400)

record Reminder : Set where
  constructor reminder
  field started nextDue : ℕ; summary : Text; details : Maybe Text

record Incident : Set where
  constructor incident
  field
    source incidentKey : Text
    activeCode deliveredCode : Maybe Text
    outbox : Maybe Alert
    reminderPlan : Maybe Reminder

newAlert : Text → ℕ → Kind → Event → Text → Text → Alert
newAlert identity now kind e code summary = alert identity kind (Event.source e) code summary
  (Event.details e) 0 now pending nothing

recoverAlert : Text → ℕ → Event → Maybe Text → Maybe Alert
recoverAlert identity now e nothing = nothing
recoverAlert identity now e (just delivered) = just (newAlert identity now recovery e delivered (toList "Recovered"))

newFailure : Text → ℕ → Incident → Event → Text → Text → Incident
newFailure identity now before e code summary = record before
  { activeCode = just code ; outbox = just (newAlert identity now failure e code summary)
  ; reminderPlan = just (reminder now (nextReminderAfter now now) summary (Event.details e)) }

reconcile : Text → ℕ → Incident → Event → Incident
reconcile identity now before e with Event.status e
... | progress = before
... | recovery with Incident.activeCode before
...   | nothing = before
...   | just active = record before
  { activeCode = nothing ; outbox = recoverAlert identity now e (just active) ; reminderPlan = nothing }
reconcile identity now before e | failure code summary with Incident.activeCode before
... | nothing = newFailure identity now before e code summary
... | just active with active ≟Text code
...   | yes same with Incident.reminderPlan before
...     | just plan = before
...     | nothing = record before { reminderPlan = just (reminder now (nextReminderAfter now now) summary (Event.details e)) }
reconcile identity now before e | failure code summary | just active | no different = newFailure identity now before e code summary

-- A new incident's mail is eligible at the time of detection. The daily
-- statistics schedule is independent of this decision.
firstFailureAlertIsDueNow : ∀ identity now before source key code summary details →
  Incident.activeCode before ≡ nothing →
  Σ Alert (λ queued →
    Incident.outbox (reconcile identity now before (event source key (failure code summary) details)) ≡ just queued ×
    Alert.nextDue queued ≡ now)
firstFailureAlertIsDueNow identity now before source key code summary details inactive
  rewrite inactive = _ , refl , refl

duplicateFailurePreservesAllState : ∀ identity now before source key code summary details plan →
  Incident.activeCode before ≡ just code →
  Incident.reminderPlan before ≡ just plan →
  reconcile identity now before (event source key (failure code summary) details) ≡ before
duplicateFailurePreservesAllState identity now before source key code summary details plan active scheduled
  rewrite active with code ≟Text code
... | yes _ rewrite scheduled = refl
... | no impossible = ⊥-elim (impossible refl)

progressPreservesIncident : ∀ identity now before source key details →
  reconcile identity now before (event source key progress details) ≡ before
progressPreservesIncident identity now before source key details = refl

recoveryCancelsReminders : ∀ identity now before source key details active →
  Incident.activeCode before ≡ just active →
  Incident.reminderPlan (reconcile identity now before (event source key recovery details)) ≡ nothing
recoveryCancelsReminders identity now before source key details active activeEqual rewrite activeEqual = refl

recoveryAfterFailureIsDueNow : ∀ identity now before source key details active →
  Incident.activeCode before ≡ just active →
  Σ Alert (λ queued →
    Incident.outbox (reconcile identity now before (event source key recovery details)) ≡ just queued ×
    Alert.nextDue queued ≡ now)
recoveryAfterFailureIsDueNow identity now before source key details active activeEqual rewrite activeEqual = _ , refl , refl

repeatedRecoveryPreservesRetry : ∀ identity now before source key details →
  Incident.activeCode before ≡ nothing →
  reconcile identity now before (event source key recovery details) ≡ before
repeatedRecoveryPreservesRetry identity now before source key details inactive rewrite inactive = refl

data Outcome : Set where
  disabled notNeeded sent retryPending exhausted authRequired unavailable : Outcome

outcome : Incident → Outcome
outcome before with Incident.outbox before
... | nothing = notNeeded
... | just a with Alert.delivery a
...   | exhausted = exhausted
...   | pending with Alert.lastError a
...     | nothing = retryPending
...     | just authRequired = authRequired
...     | just unavailable = unavailable

-- Only one message can be pending. A late wake coalesces missed reminders;
-- it never creates a backlog of one message per missed scheduled time.
remind : Text → ℕ → Incident → Incident
remind identity now before with Incident.outbox before
... | just queued = before
... | nothing with Incident.activeCode before | Incident.reminderPlan before
...   | nothing | _ = before
...   | just code | nothing = before
...   | just code | just plan with now <ᵇ Reminder.nextDue plan
...     | true = before
...     | false = record before
  { outbox = just (newAlert identity now failure
      (event (Incident.source before) (Incident.incidentKey before)
        (failure code (toList "Still unresolved: " ++ Reminder.summary plan)) (Reminder.details plan))
      code (toList "Still unresolved: " ++ Reminder.summary plan))
  ; reminderPlan = just (record plan { nextDue = nextReminderAfter (Reminder.started plan) now }) }

pendingMailIsNotReplacedByReminder : ∀ identity now before queued →
  Incident.outbox before ≡ just queued → remind identity now before ≡ before
pendingMailIsNotReplacedByReminder identity now before queued queuedEqual rewrite queuedEqual = refl

noReminderBeforeDue : ∀ identity now before code plan →
  Incident.outbox before ≡ nothing → Incident.activeCode before ≡ just code →
  Incident.reminderPlan before ≡ just plan → (now <ᵇ Reminder.nextDue plan) ≡ true →
  remind identity now before ≡ before
noReminderBeforeDue identity now before code plan empty active scheduled early
  rewrite empty | active | scheduled | early = refl

-- SMTP success changes only delivered-code bookkeeping and the queued alert.
-- The active failure episode is cleared by a recovery event, not by sending.
advance : ℕ → Maybe Reminder → Maybe Reminder
advance now nothing = nothing
advance now (just plan) = just (record plan { nextDue = nextReminderAfter (Reminder.started plan) now })

accepted : ℕ → Incident → Alert → Incident
accepted now before a with Alert.kind a
... | failure = record before { deliveredCode = just (Alert.code a) ; outbox = nothing
  ; reminderPlan = advance now (Incident.reminderPlan before) }
... | recovery = record before { deliveredCode = nothing ; outbox = nothing }

acceptedDoesNotResolveIncident : ∀ now before a → Incident.activeCode (accepted now before a) ≡ Incident.activeCode before
acceptedDoesNotResolveIncident now before a with Alert.kind a
... | failure = refl
... | recovery = refl

acceptedClearsOnlyQueuedAlert : ∀ now before a → Incident.outbox (accepted now before a) ≡ nothing
acceptedClearsOnlyQueuedAlert now before a with Alert.kind a
... | failure = refl
... | recovery = refl
