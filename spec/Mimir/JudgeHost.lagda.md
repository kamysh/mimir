# When should work continue, wait or stop?

Route each alert to the obligation that caused it. Answering one question cancels
its reminders while review confirmation and other questions retain separate
identities.

An operator answers one question while another remains open. Only
the first reminder ends.

One switch for all reminders would be easier to maintain but
would hide the second question.

A shell exit code loses the difference between a missing review and a question the
operator can answer. `Exit` describes what the caller can observe at process level.
`Remedy` and the later continuation retain the information required to resume work.
Read the conversion in that direction because the integer alone cannot recover the
missing context.

```agda
{-# OPTIONS --safe #-}
-- CLI/watch policy around the existing review controller. Model claims are
-- never accepted as reports here: the runner/receipt composition produces the
-- report, then this module derives process status and watch behavior from it.
module Mimir.JudgeHost where

open import Data.Integer.Show using (show)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Product using (Σ; _×_; _,_)
import Mimir.NotificationIncident as Mail
import Mimir.PublicEncoding as Encoding
import Mimir.ReviewObservation as O
open import Data.Bool using (Bool; true; false; _∨_)
open import Data.List using (List; _++_)
open import Data.Nat using (ℕ)
open import Data.String using (toList)
open import Relation.Nullary using (does)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)
import Mimir.JudgeRevisionPolicy as Recovery
import Mimir.JudgeStateRecords as Records

open import Mimir.UUIDGroups using (UUID)

module State = Records.Over UUID

data Exit : Set where success invalidConfig incomplete alreadyRunning unavailable : Exit

code : Exit → ℕ
code success = 0
code invalidConfig = 2
code incomplete = 3
code alreadyRunning = 4
code unavailable = 5

-- Each case names a correction the operator can make. The observed detail
-- travels with the action all the way to the immediate notification.
data Remedy : Set where
  correctConfiguration restoreStateAccess restoreDatabaseSetup
    restoreToolClient selectWorkingBackend restoreLogAccess restoreMailAccess : Text → Remedy

guidance : Remedy → Text
guidance (correctConfiguration detail) = detail ++ toList ". Correct the named setting in the judge configuration and save it."
guidance (restoreStateAccess detail) = detail ++ toList ". Restore access to the state directory or select an accessible one."
guidance (restoreDatabaseSetup detail) = detail ++ toList ". Restore the database prerequisite named above or correct the configured database connection."
guidance (restoreToolClient detail) = detail ++ toList ". Select a working, compatible Mimir MCP command in the judge configuration."
guidance (restoreLogAccess detail) = detail ++ toList ". Restore write access to the configured log directory or select a writable directory."
guidance (restoreMailAccess detail) = detail ++ toList ". Restore access to the mail outbox or repair the configured mail account. Pending mail uses the corrected settings."
guidance (selectWorkingBackend detail) = detail ++ toList ". Choose an available judge backend or restore access to the configured one."

-- Only an identified remedy can produce a judge failure email. The existing
-- incident queue deduplicates its key and makes a new message due immediately.
data ActionRequired : Set where
  missingReview : O.Pin → ActionRequired
  review : Recovery.Case → ActionRequired
  question : UUID → Recovery.Case → ActionRequired
  prerequisite : Remedy → ActionRequired

reviewKey : Encoding.Formatting → O.Pin → Text
reviewKey format chosen = toList "review/" ++ Encoding.Formatting.uuidText format (O.Pin.identity chosen) ++
  toList "/" ++ toList (show (O.Pin.sourceRevision chosen))

savedReview : Encoding.Formatting → O.Pin → Mail.Event
savedReview format chosen = Mail.event (toList "judge-review") (reviewKey format chosen)
  Mail.recovery (just (toList "PostgreSQL confirmed this source revision's review."))

-- A question has its own PostgreSQL-issued identity. Answering it resolves
-- that request for information; review completion still requires its receipt.
answeredQuestion : Encoding.Formatting → UUID → O.Pin → Text → Mail.Event
answeredQuestion format identifier chosen answer = Mail.event (toList "judge-review")
  (reviewKey format chosen ++ toList "/question/" ++ Encoding.Formatting.uuidText format identifier)
  Mail.recovery (just (toList "Your answer is saved. If the review is still pending, open it in mimir judge diagnose to inspect and approve a draft."))

```

## Which instructions belong in a missing review reminder?

When the current case identifies a missing finding, keep the review incident
and offer a retry from the original evidence. For example, an earlier judge
asked the host to save a review without supplying one. A person has no
question to answer. The retry prepares a draft and saving needs separate
approval. A generic repair command opens a conversation that can replay
the original misunderstanding. A targeted retry takes the reader straight
to the draft. Do not infer database availability from the absence of a
transcript link. The case and the transcript can be saved at different times.

```agda
retryCommand : Encoding.Formatting → O.Pin → Text
retryCommand format chosen = toList "mimir judge repair --experience " ++
  Encoding.Formatting.uuidText format (O.Pin.identity chosen) ++ toList " --revision " ++
  toList (show (O.Pin.sourceRevision chosen)) ++ toList " --retry"

alert : Encoding.Formatting → ActionRequired → Mail.Event
alert format (missingReview chosen) = Mail.event (toList "judge-review") (reviewKey format chosen)
  (Mail.failure (toList "review_requires_repair") (toList "The judge returned no review to save. No answer is needed."))
  (just (toList "Prepare a draft from the original evidence. Inspect it before saving.\n" ++ retryCommand format chosen))
alert format (review problem) = Mail.event (toList "judge-review") (reviewKey format chosen)
  (Mail.failure (toList "review_requires_repair") (Recovery.instructions (Recovery.Case.choice problem)))
  (just (toList "Open this review and choose a remedy: mimir judge repair --experience " ++
    identity ++ toList " --revision " ++ revision))
  where
  chosen = Recovery.Case.selected problem
  identity = Encoding.Formatting.uuidText format (O.Pin.identity chosen)
  revision = toList (show (O.Pin.sourceRevision chosen))
alert format (question identifier problem) = Mail.event (toList "judge-review")
  (reviewKey format chosen ++ toList "/question/" ++ Encoding.Formatting.uuidText format identifier)
  (Mail.failure (toList "review_needs_answer") (Recovery.instructions (Recovery.Case.choice problem)))
  (just (Recovery.instructions (Recovery.Case.choice problem)))
  where chosen = Recovery.Case.selected problem
alert format (prerequisite remedy) = Mail.event (toList "judge") (codeOf remedy)
  (Mail.failure (codeOf remedy) (guidance remedy)) (just (guidance remedy))
  where
  codeOf : Remedy → Text
  codeOf (correctConfiguration _) = toList "invalid_config"
  codeOf (restoreStateAccess _) = toList "state_unavailable"
  codeOf (restoreDatabaseSetup _) = toList "database_setup"
  codeOf (restoreToolClient _) = toList "mcp_unavailable"
  codeOf (selectWorkingBackend _) = toList "backend_unavailable"
  codeOf (restoreLogAccess _) = toList "logging_unavailable"
  codeOf (restoreMailAccess _) = toList "notification_unavailable"

restoredPrerequisite : Encoding.Formatting → Remedy → Mail.Event
restoredPrerequisite format remedy = Mail.event (Mail.Event.source original)
  (Mail.Event.incidentKey original) Mail.recovery (just (toList "The judge verified the prerequisite is available again."))
  where original = alert format (prerequisite remedy)

retryKeepsReviewIdentity : ∀ format chosen →
  Mail.Event.incidentKey (alert format (missingReview chosen)) ≡ reviewKey format chosen
retryKeepsReviewIdentity format chosen = refl

retryTargetsSelectedRevision : ∀ format chosen →
  Mail.Event.details (alert format (missingReview chosen)) ≡
    just (toList "Prepare a draft from the original evidence. Inspect it before saving.\n" ++ retryCommand format chosen)
retryTargetsSelectedRevision format chosen = refl

answeredQuestionMatchesAlert : ∀ format identifier problem answer →
  Mail.Event.incidentKey (answeredQuestion format identifier (Recovery.Case.selected problem) answer) ≡
  Mail.Event.incidentKey (alert format (question identifier problem))
answeredQuestionMatchesAlert format identifier problem answer = refl

answerCancelsQuestionReminders : ∀ format identifier chosen answer identity now before active →
  Mail.Incident.activeCode before ≡ just active →
  Mail.Incident.reminderPlan (Mail.reconcile identity now before
    (answeredQuestion format identifier chosen answer)) ≡ nothing
answerCancelsQuestionReminders format identifier chosen answer identity now before active same
  rewrite same = refl

-- The storage adapter supplies the pre- and post-state of the matching
-- incident. Repeated reports reuse its delivery state.
record Reconciled (event : Mail.Event) : Set where
  field
    identity : Text
    now : ℕ
    before after : Mail.Incident
    sameSource : Mail.Incident.source before ≡ Mail.Event.source event
    sameKey : Mail.Incident.incidentKey before ≡ Mail.Event.incidentKey event
    applied : after ≡ Mail.reconcile identity now before event

Recorded : Encoding.Formatting → ActionRequired → Set
Recorded format action = Reconciled (alert format action)

newActionIsDueNow : ∀ format action (receipt : Recorded format action) →
  Mail.Incident.activeCode (Reconciled.before receipt) ≡ nothing →
  Σ Mail.Alert (λ queued → Mail.Incident.outbox (Reconciled.after receipt) ≡ just queued ×
    Mail.Alert.nextDue queued ≡ Reconciled.now receipt)
newActionIsDueNow format (missingReview chosen) receipt inactive
  rewrite Reconciled.applied receipt = Mail.firstFailureAlertIsDueNow _ _ _ _ _ _ _ _ inactive
newActionIsDueNow format (review problem) receipt inactive
  rewrite Reconciled.applied receipt = Mail.firstFailureAlertIsDueNow _ _ _ _ _ _ _ _ inactive
newActionIsDueNow format (question identifier problem) receipt inactive
  rewrite Reconciled.applied receipt = Mail.firstFailureAlertIsDueNow _ _ _ _ _ _ _ _ inactive
newActionIsDueNow format (prerequisite remedy) receipt inactive
  rewrite Reconciled.applied receipt = Mail.firstFailureAlertIsDueNow _ _ _ _ _ _ _ _ inactive

```

A corrected input can make immediate progress. A provider reset is a future
condition. Combining both into “retry now” could run a tight loop during an outage.
The alternatives in `Continuation` distinguish the wake conditions before
`reportExit` reduces a batch to a process result.

```agda
data Continuation : Set where
  scan whenWorkArrives whenLockReleased whenDatabaseReturns whenProviderAvailable : Continuation
  scheduled : List Recovery.Entry → Continuation
  whenCorrected : Remedy → Continuation
  whenProviderResets : ℕ → Continuation

-- The report is for display. Its producer must also supply the next action.
record Batch : Set where
  constructor batch
  field report : State.Report; continuation : Continuation; readDatabase : Bool

record Outcome : Set where
  constructor outcome
  field readDatabase : Bool; exit : Exit; continuation : Continuation

is : Text → Text → Bool
is actual expected = does (actual ≟Text expected)

reportExit : State.Report → Exit
reportExit report with is status (toList "idle") ∨ is status (toList "complete")
  where status = State.Report.status report
... | true = success
... | false with is (State.Report.status report) (toList "partial") ∨ is (State.Report.status report) (toList "blocked")
...   | true = incomplete
...   | false = unavailable

outcomeOf : Batch → Outcome
outcomeOf (batch report next read) = outcome read (reportExit report) next
```
