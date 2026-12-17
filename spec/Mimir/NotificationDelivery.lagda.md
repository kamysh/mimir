# When should a delivery retry or stop?

A failed send must remain distinguishable from confirmed delivery. Retiring an
alert when a worker starts would lose it on a connection failure.

If a sender fails before confirming delivery, the pending alert
remains available for retry.

Retiring it at dispatch prevents a duplicate after a lost reply
but can lose the only warning.

Sending a message can outlive the deadline observed by the supervisor. Retrying at
the instant the deadline expires risks two live senders. The model stores an owner
during active work and keeps it through cleanup. A slot becomes available for
another send only through the corresponding transition.

```agda
{-# OPTIONS --safe #-}
-- Notification delivery owns its resources independently of review work.
-- These are transient process states, not stored recovery checkpoints. The
-- original complete message is the input of every fresh delivery attempt.
-- Configured delivery deadlines and retry delays are clock events. They do
-- not constrain review work. The queue retains failed or exhausted messages;
-- it never preserves a partially executed SMTP/OAuth operation.
-- Daily-report calendar wakes require the user's configured local delivery
-- time. Calendar interpretation is external: a skipped clock time uses the
-- first valid time afterward; a repeated time uses its first occurrence.
-- A successful report's day prevents another delivery for that same day.
module Mimir.NotificationDelivery where

open import Data.Bool using (true)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text)
open import Mimir.UUIDGroups using (UUID)
import Mimir.NotificationConfig as Configuration

record Policy : Set where
  constructor deliveryPolicy
  field timeoutSeconds retrySeconds maxAttempts : ℕ

configuredPolicy : Configuration.Config → Policy
configuredPolicy settings = deliveryPolicy (Configuration.Config.timeoutSeconds settings)
  (Configuration.Config.retrySeconds settings) (Configuration.Config.maxAttempts settings)

record Message : Set where
  constructor notificationMessage
  field identity : UUID; subject body : Text; policy : Policy

data Delivery : Set where
  idle : Delivery
  starting : Message → ℕ → Delivery
  active : Message → Text → ℕ → Delivery -- transient owner; remaining attempts
  cleaning : Message → Text → Text → Text → Delivery
  needsInput : Message → Text → Text → Delivery
  cleaningRetry : Message → Text → ℕ → Delivery
  waiting : Message → ℕ → Delivery
  exhausted : Message → Delivery

data DeliveryEvent : Set where
  enqueue : Message → DeliveryEvent
  acquired : Text → DeliveryEvent
  failed : Text → Text → DeliveryEvent
  stopped : DeliveryEvent -- confirms all work/resources of the owned attempt stopped
  sentAndStopped : DeliveryEvent
  retryOriginal : DeliveryEvent
  deliveryRestored : Configuration.Config → DeliveryEvent
  temporaryFailure : DeliveryEvent
  deadlineExpired retryDelayExpired : ℕ → DeliveryEvent

restartDelivery : Message → Configuration.Config → Delivery
restartDelivery message settings =
  starting (record message { policy = configuredPolicy settings }) (Configuration.Config.maxAttempts settings)

```

Read the counter as the attempts still available for this message. Resetting it on a
timer tick would let an outage produce unlimited retries. Cleanup is the point at
which the supervisor can decide between a delay and exhaustion.

| Starting state | Observation | Next decision |
| --- | --- | --- |
| Active | Temporary failure or configured deadline | Stop the owned sender |
| Cleaning for retry | Stopped with attempts left | Wait for the configured delay |
| Cleaning for retry | Stopped with zero left | Mark exhausted |
| Waiting | Delay expires | Start with the remaining allowance |
| Exhausted | Delivery restored with enabled settings | Restart under the new policy |

```agda
data DeliveryStep : Delivery → DeliveryEvent → Delivery → Set where
  begin : ∀ message → DeliveryStep idle (enqueue message) (starting message (Policy.maxAttempts (Message.policy message)))
  own : ∀ message owner remaining → DeliveryStep (starting message (suc remaining)) (acquired owner) (active message owner remaining)
  noAttempts : ∀ message → DeliveryStep (starting message zero) stopped (exhausted message)
  failureBeforeOwnership : ∀ message remaining reason guidance →
    DeliveryStep (starting message remaining) (failed reason guidance) (needsInput message reason guidance)
  failureOwned : ∀ message owner remaining reason guidance →
    DeliveryStep (active message owner remaining) (failed reason guidance) (cleaning message owner reason guidance)
  cleanupConfirmed : ∀ message owner reason guidance →
    DeliveryStep (cleaning message owner reason guidance) stopped (needsInput message reason guidance)
  sent : ∀ message owner remaining → DeliveryStep (active message owner remaining) sentAndStopped idle
  retryable : ∀ message owner remaining →
    DeliveryStep (active message owner remaining) temporaryFailure (cleaningRetry message owner remaining)
  timedOut : ∀ message owner remaining →
    DeliveryStep (active message owner remaining)
      (deadlineExpired (Policy.timeoutSeconds (Message.policy message))) (cleaningRetry message owner remaining)
  scheduleRetry : ∀ message owner remaining →
    DeliveryStep (cleaningRetry message owner (suc remaining)) stopped (waiting message (suc remaining))
  attemptsUsed : ∀ message owner →
    DeliveryStep (cleaningRetry message owner zero) stopped (exhausted message)
  automaticRetry : ∀ message remaining →
    DeliveryStep (waiting message (suc remaining))
      (retryDelayExpired (Policy.retrySeconds (Message.policy message))) (starting message (suc remaining))
  restoredAfterExhaustion : ∀ message settings → Configuration.Config.enabled settings ≡ true →
    DeliveryStep (exhausted message) (deliveryRestored settings) (restartDelivery message settings)
  restoredAfterFailure : ∀ message reason guidance settings → Configuration.Config.enabled settings ≡ true →
    DeliveryStep (needsInput message reason guidance) (deliveryRestored settings) (restartDelivery message settings)
  freshRetry : ∀ message reason guidance →
    DeliveryStep (needsInput message reason guidance) retryOriginal (starting message (Policy.maxAttempts (Message.policy message)))

retryStartsFromOriginalInput : ∀ message reason guidance after →
  DeliveryStep (needsInput message reason guidance) retryOriginal after → after ≡ starting message (Policy.maxAttempts (Message.policy message))
retryStartsFromOriginalInput message reason guidance .(starting message (Policy.maxAttempts (Message.policy message))) (freshRetry .message .reason .guidance) = refl

-- A temporary failure has an automatic restart path after cleanup. No user
-- action, new review, configuration edit or new message is needed.
temporaryFailureSchedulesRetry : ∀ message owner remaining →
  DeliveryStep (cleaningRetry message owner (suc remaining)) stopped (waiting message (suc remaining))
temporaryFailureSchedulesRetry = scheduleRetry

configuredClockRestartsOriginal : ∀ message remaining →
  DeliveryStep (waiting message (suc remaining))
    (retryDelayExpired (Policy.retrySeconds (Message.policy message))) (starting message (suc remaining))
configuredClockRestartsOriginal = automaticRetry

ownedFailureRequiresCleanup : ∀ message owner reason guidance event →
  DeliveryStep (cleaning message owner reason guidance) event (needsInput message reason guidance) → event ≡ stopped
ownedFailureRequiresCleanup message owner reason guidance .stopped (cleanupConfirmed .message .owner .reason .guidance) = refl

-- The review transition is available for every delivery state, including a
-- stalled provider and a delivery waiting for user input. A mail failure can
-- never change the review state or remove a permitted review transition.
module Alongside (Review ReviewEvent : Set) (ReviewStep : Review → ReviewEvent → Review → Set) where
  State = Review × Delivery

  data Event : Set where
    review : ReviewEvent → Event
    delivery : DeliveryEvent → Event

  data Step : State → Event → State → Set where
    reviewProgress : ∀ before after worker event → ReviewStep before event after →
      Step (before , worker) (review event) (after , worker)
    deliveryProgress : ∀ reviewState before event after → DeliveryStep before event after →
      Step (reviewState , before) (delivery event) (reviewState , after)

  reviewNeverWaitsForMail : ∀ before after event worker → ReviewStep before event after →
    Step (before , worker) (review event) (after , worker)
  reviewNeverWaitsForMail before after event worker = reviewProgress before after worker event

  deliveryCannotChangeReview : ∀ before event after → Step before (delivery event) after → proj₁ after ≡ proj₁ before
  deliveryCannotChangeReview before event after (deliveryProgress _ _ _ _ _) = refl
```

## Charge only an owned delivery

A single deadline covers authentication, refresh and sending. Password and
anonymous delivery need no token lock. A busy token lock postpones work
without charging a send. Start the retry interval after cleanup. For example,
a twenty-second attempt followed by ten seconds of delay retries no earlier
than thirty seconds after it began. Scheduling from the beginning would
permit an immediate repeat. Give an exhausted message a fresh budget when
the operator verifies repaired settings. Preserve its identity. Reject a
late receipt when the current reservation changed while sending.

```agda
open import Data.Nat using (_+_; _<_)
open import Data.Nat.Properties using (m≤m+n; +-suc)
import Data.Nat as Nat
open import Data.Bool using (Bool; true; false)

charge : Bool → ℕ → ℕ
charge false n = n
charge true n = suc n

retryAt : ℕ → ℕ → ℕ
retryAt finished delay = finished + delay

afterCleanup : ∀ finished delay → finished < retryAt finished (suc delay)
afterCleanup finished delay rewrite +-suc finished delay = Nat.s≤s (m≤m+n finished delay)

record Reservation : Set where
  field generation : ℕ
        alert : UUID

data Receipt (original : Reservation) : Reservation → Set where
  matching : Receipt original original

cannotOverwriteNewer : ∀ {original current} → Receipt original current →
  Reservation.generation current ≡ Reservation.generation original
cannotOverwriteNewer matching = refl

busyPreservesBudget : ∀ attempts → charge false attempts ≡ attempts
busyPreservesBudget attempts = refl
```

## When can a queued review reminder leave the machine?

Read the local report and withdraw known handoffs before checking the
remaining review alerts against current cases. For example, a reminder
may already be overdue when the watcher starts. An unreadable report is
not evidence that this reminder still belongs to a person. Keep review
alerts private until both reads succeed. Retry unavailable reads after
thirty seconds or when the queue changes. A missing report on first use
is an empty history. A failed withdrawal is an incomplete check.

Discarding mail on a failed read would lose genuine questions. Stopping
the worker would also silence independent service alerts. Instead, limit
the pause to review reminders and check the exact incident key and error
code again before delivery. A completed check can retire an obsolete key
without sending a message claiming that the review was saved.

A genuine failure being retried has no action for the user. Preserve its
exact key and code without delivering another reminder. For example, when
a backend restriction lifts, the next scan can start before review
confirmation. Deleting the incident then would lose its recovery message.
Once a review or answer is confirmed, let its owner enqueue recovery before
closing the case. A stale revision, replaced question or erroneous handoff
has no remaining obligation and may be withdrawn silently. Deferring every
unmatched key would keep those obsolete incidents forever.

```agda
data Check : Set where incomplete reconciled : Check
data Obligation : Set where actionable retrying confirmed obsolete : Obligation
```

A queued message may outlive the review question it describes. Recheck the
obligation before sending. `bothChecksRequired` and `onlyObsoleteWithdrawn` separate
evidence that permits sending from evidence that permits removal. An inability to
establish either fact cannot safely stand for both.

```agda
data ReviewMail : Set where deferMail withdrawMail permitMail : ReviewMail

reviewMail : Check → Check → Obligation → ReviewMail
reviewMail incomplete _ _ = deferMail
reviewMail reconciled incomplete _ = deferMail
reviewMail reconciled reconciled actionable = permitMail
reviewMail reconciled reconciled obsolete = withdrawMail
reviewMail reconciled reconciled retrying = deferMail
reviewMail reconciled reconciled confirmed = deferMail

bothChecksRequired : ∀ localReport database obligation →
  reviewMail localReport database obligation ≡ permitMail →
  (localReport ≡ reconciled) × (database ≡ reconciled) × (obligation ≡ actionable)
bothChecksRequired incomplete _ _ ()
bothChecksRequired reconciled incomplete _ ()
bothChecksRequired reconciled reconciled actionable refl = refl , refl , refl
bothChecksRequired reconciled reconciled retrying ()
bothChecksRequired reconciled reconciled confirmed ()
bothChecksRequired reconciled reconciled obsolete ()

onlyObsoleteWithdrawn : ∀ localReport database obligation →
  reviewMail localReport database obligation ≡ withdrawMail → obligation ≡ obsolete
onlyObsoleteWithdrawn incomplete _ _ ()
onlyObsoleteWithdrawn reconciled incomplete _ ()
onlyObsoleteWithdrawn reconciled reconciled actionable ()
onlyObsoleteWithdrawn reconciled reconciled retrying ()
onlyObsoleteWithdrawn reconciled reconciled confirmed ()
onlyObsoleteWithdrawn reconciled reconciled obsolete refl = refl
```
