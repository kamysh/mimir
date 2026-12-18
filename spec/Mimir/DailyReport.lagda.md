# Which days and decisions belong in a daily report?

An operator needs to distinguish work arriving, an earlier source changing
and the judge finishing a review. Report those separately for the configured
database. Name the database scope and local calendar clearly. The current
backlog counts observations still waiting for their current revision. It is
a snapshot, so subtracting reviews from arrivals does not reconstruct it.
The watcher’s last local status is a separate observation. Say when it is
unavailable. Include the current action for each verified outstanding case.
Never include a rejected turn or private draft in mail.

A new observation on Tuesday is corrected twice on Wednesday.
One automatic review on Thursday can clear that observation. This accounts
for one arrival, two revisions and one judge review. The number of sources
replaced while a particular batch ran answers a different question.

One total for all events is inexpensive to explain but makes
correction look like new work. Three counts with separate running totals
make the change visible. Use one consistent database snapshot for the
baseline, each day and the backlog. The report cannot combine numbers
read on opposite sides of an intervening commit.

Take an observation entered on Monday and corrected on Tuesday. Counting every
revision as an arrival would inflate Tuesday’s workload. `revisionIsNotArrival`
records that distinction. The snapshot and day selection then separate work
outstanding at a boundary from events that happened during the day.

```agda
{-# OPTIONS --safe #-}
module Mimir.DailyReport where

import Data.Empty
import Data.Nat.Properties
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤?_; _≤_; _<_; _⊓_)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

data Event : Set where
  recorded revised judged otherReview : Event

record Counts : Set where
  constructor totals
  field arrivals changes reviews : ℕ

add : Counts → Counts → Counts
add (totals a c r) (totals x y z) = totals (a + x) (c + y) (r + z)

count : List Event → Counts
count [] = totals 0 0 0
count (recorded ∷ rest) = add (totals 1 0 0) (count rest)
count (revised ∷ rest) = add (totals 0 1 0) (count rest)
count (judged ∷ rest) = add (totals 0 0 1) (count rest)
count (otherReview ∷ rest) = count rest

revisionIsNotArrival : ∀ history →
  Counts.arrivals (count (revised ∷ history)) ≡ Counts.arrivals (count history)
revisionIsNotArrival history = refl

record Snapshot : Set where
  field beforeFirst : Counts
        onDay : ℕ → List Event
        pending : ℕ

record Row : Set where
  constructor row
  field day : ℕ
        daily cumulative : Counts

rows : Snapshot → ℕ → ℕ → Counts → List Row
rows snapshot day zero prior = []
rows snapshot day (suc n) prior =
  row day dailyTotal running ∷ rows snapshot (suc day) n running
  where
  dailyTotal = count (Snapshot.onDay snapshot day)
  running = add prior dailyTotal
```

## When a report becomes due

Delivery requires enabled email and a chosen local time. Calendar services
supply ordered local days and instants. A day runs from its first midnight
up to the next midnight, excluding the latter. Never approximate that by a
fixed number of hours. A skipped delivery minute moves to the next valid
minute. For a repeated time use the earlier instant. A missing boundary,
unreadable date or unrepresentable successor is an error. Keep the cursor.

For example, a scheduled 02:30 may be skipped when clocks advance to 03:00.
Skipping that day would lose the report. Moving to 03:00 preserves it.
During a backward clock change compare instants, since the second 01:10
can be later than the first 01:30. The calendar supplies a finite ordered
sequence of candidate minutes beginning at the requested time. Both the wake timer and the delivery gate use the resolved instant.
Checking only the wall clock at the gate can delay a due report by a day. A missing
schedule is distinct from a configured time that cannot be resolved.

```agda
data Minute : Set where
  skipped : Minute
  ordinary : ℕ → Minute
  repeated : ℕ → ℕ → Minute

resolve : List Minute → Maybe ℕ
resolve [] = nothing
resolve (skipped ∷ rest) = resolve rest
resolve (ordinary instant ∷ _) = just instant
resolve (repeated a b ∷ _) = just (a ⊓ b)

firstOccurrence : ∀ a b later → resolve (repeated a b ∷ later) ≡ just (a ⊓ b)
firstOccurrence _ _ _ = refl

data Schedule : Set where
  disabled : Schedule
  enabled : List Minute → Schedule

data Plan : Set where
  wait calendarError : Plan
  send : ℕ → ℕ → Plan

range : Maybe ℕ → ℕ → Plan
range nothing yesterday = send yesterday yesterday
range (just last) yesterday with suc last ≤? yesterday
... | yes _ = send (suc last) yesterday
... | no _ = wait

plan : Schedule → ℕ → ℕ → Maybe ℕ → Plan
plan disabled _ _ _ = wait
plan (enabled minutes) now yesterday cursor with resolve minutes
... | nothing = calendarError
... | just due with due ≤? now
...   | no _ = wait
...   | yes _ = range cursor yesterday

ordered : ∀ cursor yesterday first last →
  range cursor yesterday ≡ send first last → first ≤ last
ordered nothing yesterday .yesterday .yesterday refl = Data.Nat.Properties.≤-refl
ordered (just prior) yesterday first last eq with suc prior ≤? yesterday
... | yes fits with eq
...   | refl = fits
ordered (just prior) yesterday first last () | no _
```

## Catch up without losing days

For the first report choose only yesterday. Later, resume immediately after
the last successfully reported day. If Friday was last delivered and it is
Tuesday after delivery time, send one message covering Saturday through
Monday in order. Sending only Monday loses two days. Sending three messages
would also cover them but adds mail during recovery.

A successful delivery advances the cursor through the covered day. Failure,
unknown delivery, or an interrupted write cannot prove delivery. Preserve
the last confirmed day. Delivery and recording its success are separate
effects. This protocol cannot guarantee exactly one external email if an
acknowledgement is lost. An urgent notice follows the independent
[incident schedule](NotificationIncident.lagda.md).

```agda
data Delivery : Set where acknowledged refused uncertain : Delivery

record Completion : Set where
  constructor receipt
  field first last : ℕ
        delivery : Delivery

advance : Maybe ℕ → Completion → Maybe ℕ
advance previous (receipt _ last acknowledged) = just last
advance previous (receipt _ _ refused) = previous
advance previous (receipt _ _ uncertain) = previous

data Sent (previous : Maybe ℕ) (through : ℕ) : Completion → Set where
  delivered : ∀ first → range previous through ≡ send first through →
    Sent previous through (receipt first through acknowledged)

nextUnreported : ∀ last yesterday first end →
  range (just last) yesterday ≡ send first end → first ≡ suc last
nextUnreported last yesterday first end eq with suc last ≤? yesterday
... | yes _ with eq
...   | refl = refl
nextUnreported last yesterday first end () | no _

noRepeat : ∀ previous through result → Sent previous through result →
  range (advance previous result) through ≡ wait
noRepeat previous through ._ (delivered first valid) with suc through ≤? through
... | no _ = refl
... | yes impossible = Data.Empty.⊥-elim (Data.Nat.Properties.n≮n through impossible)
```

## Tie the displayed totals to delivery

Take the previous totals and all day rows from the same snapshot. The
last row includes the final day. A zero difference between first and last
means one day. For example, the first scheduled report contains yesterday’s
row even though there are no intervening days.

Preparing the message conveys no authority to move the saved date. Another
worker could finish a newer report while an earlier acknowledgement is
delayed. Saving the earlier cursor unconditionally would make tomorrow's
report repeat days. Compare the previous cursor when recording success.
A stale result needs a fresh read. This costs another check and leaves
external delivery uncertainty visible.

```agda
open import Data.Nat using (_∸_)
open import Data.List using (length)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≢_; cong)

record Report (snapshot : Snapshot) (previous : Maybe ℕ) (through : ℕ) : Set where
  field first : ℕ
        due : range previous through ≡ send first through

  contents : List Row
  contents = rows snapshot first (suc (through ∸ first)) (Snapshot.beforeFirst snapshot)

  backlog : ℕ
  backlog = Snapshot.pending snapshot

everyDay : ∀ snapshot first days baseline →
  length (rows snapshot first days baseline) ≡ days
everyDay _ _ zero _ = refl
everyDay snapshot first (suc days) baseline =
  cong suc (everyDay snapshot (suc first) days (add baseline (count (Snapshot.onDay snapshot first))))

completeRange : ∀ {snapshot previous through} (report : Report snapshot previous through) →
  length (Report.contents report) ≡ suc (through ∸ Report.first report)
completeRange {snapshot} {previous} {through} report =
  everyDay snapshot (Report.first report) (suc (through ∸ Report.first report)) (Snapshot.beforeFirst snapshot)

```

An old delivery receipt may arrive after a newer reporting interval has become
current. Advancing the cursor using any successful send would risk skipping an
interval. `onlyCurrentDelivery` ties that change to the relevant delivery. A cursor
cannot establish exactly-once receipt at a mailbox.

```agda
data Save {snapshot previous through} (report : Report snapshot previous through) :
  Maybe ℕ → Completion → Maybe ℕ → Set where
  confirmed : Save report previous (receipt (Report.first report) through acknowledged) (just through)

onlyCurrentDelivery : ∀ {snapshot previous through} {report : Report snapshot previous through}
  {live result after} → Save report live result after →
  live ≡ previous × (Completion.delivery result ≡ acknowledged × after ≡ just through)
onlyCurrentDelivery confirmed = refl , refl , refl
```
