# Which events belong to the same notification?

Tie reminders to the unresolved obligation. A second observation of the same
failure can update it without creating another independent incident.

Observing the same open question twice updates one obligation. A
different question needs its own identity.

A fresh incident per observation preserves every sighting but
multiplies reminders.

Three distinct histories matter when a service fails. The incident remembers the
current problem, the outbox remembers the send still owed and the schedule remembers
when to remind. Combining them would make successful delivery look like recovery.
`Incident` keeps them separate so a person can receive an alert while the cause
remains active.

```agda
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
```

Take a failure observed at midnight. The first deadlines fall at 01:00, 08:00 and
the next midnight. If the machine returns at 11:00, sending two overdue messages
conveys no extra information. The subtraction measures elapsed time from the
original failure. The final branch selects the next daily boundary, which avoids
accumulating drift from late sends.

```agda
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

```

## What changes when the same problem is observed again?

Use the newest description and instructions for the same incident and failure
code. For example, a review still needs a draft after the transcript reaches
storage. The next reminder should explain how to prepare the draft. An old
warning about waiting for storage would send the reader looking for a problem
that has already cleared. Drop old details even when the new event has none.

Keeping the first message is simple but freezes obsolete advice. Starting
a new incident would send duplicate alerts and restart the retry budget.
Instead keep the first observation time, deadline and delivery history.
Refresh a queued failure in place, even if delivery is exhausted. Keep the
reminder label when the queued summary is the labelled previous summary.
Leave recovery messages alone. A message already handed to the mail server
cannot be recalled. Its receipt still matches the same delivery identity.

```agda
label : Text → Text
label summary = toList "Still unresolved: " ++ summary

refreshQueued : Text → Text → Maybe Text → Maybe Alert → Maybe Alert
refreshQueued old latest details nothing = nothing
refreshQueued old latest details (just a) with Alert.kind a
... | recovery = just a
... | failure with Alert.summary a ≟Text label old
...   | yes _ = just (record a { summary = label latest ; details = details })
...   | no _ = just (record a { summary = latest ; details = details })

refresh : Incident → Reminder → Text → Maybe Text → Incident
refresh before plan latest details = record before
  { reminderPlan = just (record plan { summary = latest ; details = details })
  ; outbox = refreshQueued (Reminder.summary plan) latest details (Incident.outbox before) }

deliveryState : Alert → Text × Kind × Text × Text × ℕ × ℕ × Delivery × Maybe LastError
deliveryState a = Alert.identity a , Alert.kind a , Alert.source a , Alert.code a ,
  Alert.attempts a , Alert.nextDue a , Alert.delivery a , Alert.lastError a

refreshPreservesDelivery : ∀ old latest details a →
  Σ Alert (λ updated → refreshQueued old latest details (just a) ≡ just updated ×
    deliveryState updated ≡ deliveryState a)
refreshPreservesDelivery old latest details (alert i k s c t d n due delivery err) with k
... | recovery = _ , refl , refl
... | failure with t ≟Text label old
...   | yes _ = _ , refl , refl
...   | no _ = _ , refl , refl

```

A progress report can arrive between a failure and its confirmation. Letting any
successful operation clear the incident would suppress the recovery the operator is
waiting for. Read the clauses in event order and watch the three fields that change
together.

| Event | Prior evidence | Effect |
| --- | --- | --- |
| Progress | Any | Preserve the incident |
| Recovery | No active code | Keep any queued work as it is |
| Recovery | Active code | Clear the active code and plan, queue recovery |
| Failure | New or different code | Start a new plan and queue the failure |
| Failure | Same code with a plan | Refresh the advice and preserve delivery history |

```agda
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
...     | just plan = refresh before plan summary (Event.details e)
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

repeatRefreshesOnlyContent : ∀ identity now before source key code summary details plan →
  Incident.activeCode before ≡ just code →
  Incident.reminderPlan before ≡ just plan →
  reconcile identity now before (event source key (failure code summary) details) ≡ refresh before plan summary details
repeatRefreshesOnlyContent identity now before source key code summary details plan active scheduled
  rewrite active with code ≟Text code
... | yes _ rewrite scheduled = refl
... | no impossible = ⊥-elim (impossible refl)

refreshKeepsDeadlineAndUsesLatestAdvice : ∀ before plan latest details →
  Incident.reminderPlan (refresh before plan latest details) ≡
    just (reminder (Reminder.started plan) (Reminder.nextDue plan) latest details)
refreshKeepsDeadlineAndUsesLatestAdvice before plan latest details = refl

refreshCannotCreateMail : ∀ before plan latest details →
  Incident.outbox before ≡ nothing → Incident.outbox (refresh before plan latest details) ≡ nothing
refreshCannotCreateMail before plan latest details empty rewrite empty = refl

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
```

The outbox test comes first. Replacing a pending message would throw away its retry
history. Even an empty outbox needs an active code, a plan and a reached deadline
before the operation can create a reminder. `noReminderBeforeDue` states the time
restriction. `acceptedDoesNotResolveIncident` shows why an acknowledgement from mail
transport cannot close the underlying review.

```agda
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
```

## A different remedy for the same review

Selecting a backend and restoring a client can be consecutive steps
toward saving one review. Changing the advice must preserve its clock.
Older outboxes used a separate code per remedy. Translate their active
codes when reading the outbox, before checking which obligations still
exist. Keep the queued receipt, delivered code, hold and schedule intact.
Changing the queued receipt could invalidate an in-flight acknowledgement.
A human question keeps its own identity and code. No other source changes.

```agda
repairCode : Text
repairCode = toList "review_requires_repair"

readCode : Text → Text → Text
readCode source code with source ≟Text toList "judge-review"
... | no _ = code
... | yes _ with code ≟Text toList "review_needs_backend"
...   | yes _ = repairCode
...   | no _ with code ≟Text toList "review_needs_client"
...     | yes _ = repairCode
...     | no _ with code ≟Text toList "review_needs_readback"
...       | yes _ = repairCode
...       | no _ = code

readIncident : Incident → Incident
readIncident i = record i { activeCode = Data.Maybe.map (readCode (Incident.source i)) (Incident.activeCode i) }

readPreservesSchedule : ∀ i →
  Incident.reminderPlan (readIncident i) ≡ Incident.reminderPlan i ×
  Incident.outbox (readIncident i) ≡ Incident.outbox i ×
  Incident.deliveredCode (readIncident i) ≡ Incident.deliveredCode i
readPreservesSchedule i = refl , refl , refl

sameObligation : ∀ id now before source key code summary details plan →
  Incident.activeCode before ≡ just code → Incident.reminderPlan before ≡ just plan →
  reconcile id now before (event source key (failure code summary) details) ≡
    refresh before plan summary details
sameObligation id now before source key code summary details plan active scheduled
  rewrite active with code ≟Text code
... | no impossible = ⊥-elim (impossible refl)
... | yes _ rewrite scheduled = refl
```
