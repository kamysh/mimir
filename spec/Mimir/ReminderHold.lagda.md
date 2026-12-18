# Pause delivery while an operator investigates

A hold belongs to the exact active question. For example, if a new
question replaces one on the same review, pausing the old one must leave
the replacement alone. Identify it by the judge-review source, the full
incident key including question identity and the review_needs_answer code.
Keep the question, its answers, the original deadline, delivery attempts and
any queued message. A hold neither answers a question nor declares recovery.

Disabling all mail hides unrelated failures. Deleting the reminder loses
its deadline and the watcher can recreate it. A persistent flag on the
current incident survives a restart and repeated observations. Clear it
on recovery or a change of failure code. The existing recovery rules
then apply. A hold cannot recall a message already handed to SMTP.

Use `mimir judge reminder-hold --input FILE` with a nonempty JSON list
of exact incident keys. Adding `--release` resumes delivery on the same
schedule. For example, a deadline passed during the pause becomes eligible
at the next scan. Missed reminders coalesce under the ordinary schedule.
The command itself never delivers mail. Check every key under the outbox
lock before saving once. Reject duplicates, a missing or changed incident,
or a wrong source or code without changing the selection. Partial success
would leave an operator unable to tell which alerts can still fire.
A repeat with the same selection is safe.

Temporarily silencing a reminder should survive another look at the same batch
without hiding a new problem. `apply` works on the incident identified by the
selection. `staleBatch` and `unselected` explain why broad updates based only on the
visible list would be unsafe. `heldIsSilent` constrains mail while the hold is
active.

```agda
{-# OPTIONS --safe #-}
module Mimir.ReminderHold where

open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Mimir.NotificationIncident as N

record Entry : Set where
  constructor entry
  field paused : Bool
        incident : N.Incident

-- The batch check covers a nonempty distinct list of current question keys.
-- Each member is selected under the same lock. Other entries are untouched.
record Check : Set where
  constructor check
  field nonempty distinct allCurrent : Bool

apply : Check → Bool → Bool → Entry → Entry
apply (check true true true) true hold (entry _ i) = entry hold i
apply _ _ _ old = old

repeat : ∀ c selected hold e →
  apply c selected hold (apply c selected hold e) ≡ apply c selected hold e
repeat (check true true true) true hold (entry flag i) = refl
repeat (check true true true) false _ _ = refl
repeat (check true true false) _ _ _ = refl
repeat (check true false _) _ _ _ = refl
repeat (check false _ _) _ _ _ = refl

staleBatch : ∀ a b selected hold e → apply (check a b false) selected hold e ≡ e
staleBatch true true _ _ _ = refl
staleBatch true false _ _ _ = refl
staleBatch false _ _ _ _ = refl

unselected : ∀ c hold e → apply c false hold e ≡ e
unselected (check true true true) _ _ = refl
unselected (check true true false) _ _ = refl
unselected (check true false _) _ _ = refl
unselected (check false _ _) _ _ = refl

-- Apply this gate to wake times, queue creation, retries and the last
-- locked check before sending, including a delivery repair.
visible : ∀ {A : Set} → Entry → Maybe A → Maybe A
visible (entry true _) _ = nothing
visible (entry false _) request = request

heldIsSilent : ∀ {A : Set} i (request : Maybe A) →
  visible (entry true i) request ≡ nothing
heldIsSilent _ _ = refl

releaseRestores : ∀ {A : Set} old i (request : Maybe A) →
  visible (apply (check true true true) true false
    (apply (check true true true) true true (entry old i))) request ≡ request
releaseRestores _ _ _ = refl

observe : Bool → Entry → N.Incident → Entry
observe true before latest = entry (Entry.paused before) latest
observe false before latest = entry false latest

sameObligation : ∀ before latest → Entry.paused (observe true before latest) ≡ Entry.paused before
sameObligation _ _ = refl

noInheritance : ∀ before latest → Entry.paused (observe false before latest) ≡ false
noInheritance _ _ = refl
```

## When the owner changes

The case store decides whether there is still a question to answer. Recheck
the source revision and question identity before delivery. An obsolete
revision or answered question ends its obligation silently. A saved review
may have a separate open question. Deleting every reminder for that review
would lose that question. A failed lookup defers delivery without spending
an attempt. This costs a read and prevents a missing report from sending old
requests. An operator disabling mail still expects local recovery to cancel
delivery. Do not save a recovery email to send when mail is re-enabled.

For example, after an answer commits the file update can fail. At the next
scan the same old question is retired even if the new review is pending.
The current remedy supplies the message. Bind the latest stored transcript
for that source before refreshing advice. Show a pending transcript as
pending. Without either, give the operator an explicit way to inspect history.

```agda
data Owner : Set where current obsolete unavailable : Owner
data Action : Set where attempt defer retire : Action

schedule : Owner → Entry → Action
schedule obsolete _ = retire
schedule unavailable _ = defer
schedule current (entry true _) = defer
schedule current (entry false _) = attempt

requiresOwner : ∀ owner entryValue → schedule owner entryValue ≡ attempt →
  owner ≡ current
requiresOwner current _ _ = refl
requiresOwner unavailable _ ()
requiresOwner obsolete _ ()

disabledRecovery : Entry → Maybe Entry
disabledRecovery _ = nothing

noDeferredRecovery : ∀ previous → disabledRecovery previous ≡ nothing
noDeferredRecovery _ = refl
```

## What happens to a file of keys?

Read the entire file as an array of strings. A key contains the literal
segments `review` and `question`, two UUIDs and a positive signed 64-bit
source revision. Compare the original string exactly against the locked
outbox. Parsing establishes the shape of a key but never rewrites it.
For example, the same key repeated twice fails even on release. Silently
ignoring the duplicate could conceal a mistake in a generated list.
An outbox read, configuration, path, lock or save failure gives exit 3.
An empty list or any missing or changed question has the same result.
On success print the selected count and whether reminders were held or
released. A successful repeat can skip the write. An in-flight SMTP send
cannot be recalled.

```agda
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)
open import Relation.Nullary using (yes; no)
open import Data.Nat using (ℕ; zero; suc)
open import Data.List using (List; []; _∷_; length)
open import Data.Bool using (_∧_; not)
open import Data.Bool.ListAction using (all)

contains : Text → List Text → Bool
contains key [] = false
contains key (k ∷ ks) with key ≟Text k
... | yes _ = true
... | no _ = contains key ks

uniqueKeys : List Text → Bool
uniqueKeys [] = true
uniqueKeys (k ∷ ks) = not (contains k ks) ∧ uniqueKeys ks

data Slot : Set where
  question other : Entry → Slot

Outbox = Text → Maybe Slot

live : Outbox → Text → Bool
live box key with box key
... | just (question _) = true
... | _ = false

batch : List Text → Outbox → Check
batch [] box = check false true true
batch keys@(_ ∷ _) box = check true (uniqueKeys keys) (all (live box) keys)

update : List Text → Bool → Outbox → Outbox
update keys release box key with box key
... | just (question e) = just (question (apply (batch keys box) (contains key keys) (not release) e))
... | otherSlot = otherSlot

data Input : Set where
  invalidFile unavailableOutbox : Input
  parsedKeys : List Text → Input

data Result : Set where
  refused : Result
  saved : Bool → ℕ → Result

```

A successful exit from an empty selection would make a script believe it had
silenced something. `successHasSelection` connects the exit to a concrete request.
The business question of whether the review has been resolved belongs to
confirmation.

```agda
command : Input → Bool → Outbox → Bool → Result
command invalidFile _ _ _ = refused
command unavailableOutbox _ _ _ = refused
command (parsedKeys _) _ _ false = refused
command (parsedKeys keys) release box true with batch keys box
... | check true true true = saved release (length keys)
... | _ = refused

exit : Result → ℕ
exit refused = 3
exit (saved _ _) = 0

successHasSelection : ∀ input release box committed n →
  command input release box committed ≡ saved release n → committed ≡ true
successHasSelection invalidFile _ _ _ _ ()
successHasSelection unavailableOutbox _ _ _ _ ()
successHasSelection (parsedKeys keys) release box true n same = refl
successHasSelection (parsedKeys keys) release box false n ()
```
