# How to get a stalled review moving

Mimir must answer three questions for the person looking at a stalled
review. What prevented progress? Who can change that? What will happen
if I choose the proposed action? A decision must be possible without
knowing a database identifier, a message format or the name of a tool.

## Decide who owes the next action

An older case may say that the judge asked Mimir to submit something.
Mimir received no finding it could submit. The user owes no answer.
Offer **Retry from original evidence** as the first action. Explain the
missing finding and that this action prepares a draft. Preserve the old
attempt for inspection. Retrying requires no invented answer.

A person may instead be asked whether an outage was planned. That is a real
question. Show the actual question and why it matters. Keep its identity
even if another question uses the same wording. An unavailable database
calls for restoring access. A provider refusal calls for checking the
account or waiting for a known reset. None of those problems is fixed by
pretending that the user has answered.

Asking everyone to rewrite a review would avoid classifying
the cause but would make the user operate the model protocol. Retrying
everything would reduce keystrokes but could bypass an actual decision and
repeatedly call an unavailable service. Classifying the outstanding obligation
requires reliable records. Missing evidence means inspect, with an explanation
of what is missing. Neither an isolated word in prose nor an earlier event
in an unrelated or superseded attempt can establish a current handoff.

A remedy should identify the next actor. A provider outage can require a service
check while a missing fact requires a witness. An undifferentiated text box makes
both appear answerable. `Cause` and `Remedy` force the choice before the interface
asks the user to do anything.

```agda
{-# OPTIONS --safe #-}
module Mimir.OperatorRecovery where

open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; suc; _≟_)
open import Data.Integer using (_<_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Mimir.Text using (Text; Nonblank)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
import Mimir.ReviewObservation as O
import Mimir.JudgeHostCoordination as Owner
import Mimir.ReviewDecision as Decision

data Service : Set where provider client database : Service

data Cause : Set where
  delegated missingFinding : Text → Cause
  human : UUID → Decision.Need → Cause
  service : Service → Text → Cause
  unknown : Text → Cause

data Remedy : Set where
  fresh inspect : Remedy
  answer : UUID → Decision.Need → Remedy
  verify : Service → Remedy

defaultAction : Cause → Remedy
defaultAction (delegated _) = fresh
defaultAction (missingFinding _) = fresh
defaultAction (human identity need) = answer identity need
defaultAction (service target _) = verify target
defaultAction (unknown _) = inspect

answerHasOwner : ∀ cause identity need → defaultAction cause ≡ answer identity need →
  cause ≡ human identity need
answerHasOwner (human identity need) .identity .need refl = refl

data Evidence : Set where
  handoff noFinding : Text → Evidence
  inconclusive : Text → Evidence

classify : Maybe Cause → Evidence → Cause
classify (just active) _ = active
classify nothing (handoff reason) = delegated reason
classify nothing (noFinding reason) = missingFinding reason
classify nothing (inconclusive reason) = unknown reason

currentObligationWins : ∀ active history →
  defaultAction (classify (just active) history) ≡ defaultAction active
currentObligationWins _ _ = refl
```

## Inspect, choose, then start

Opening the list, moving the selection, reading evidence, changing pages and
returning to the list must have no effect on the review. Resolve the selection
by identity even when a refresh rearranges the list. Show the current reason
first. A second deliberate action starts the advertised remedy. An explicit
request to retry the same handoff must take the identical route. The model
must not see an empty operator message, the failed conversation, an earlier
draft or a fabricated request for advice.

The following explicit selection applies only while a case is still visible.
The watcher independently [retires erroneous handoffs](HandoffRecovery.lagda.md)
without waiting for a user action.

For example, if an old failed attempt asked the host to execute a tool,
putting that text into another conversation can elicit the same request.
Using only the stored source and answers costs a fresh read but removes the
loop. Continuing the conversation is useful when discussing a real draft.
Keep it a separate action with separate input.

The case is bound to one observation, project, source revision and prior
review revision. A fresh read must show it is still pending.
Every saved answer used here carries that same selection. Reusing an answer
by wording alone would be cheap but could move a decision to another project.
If a corrected observation repeats the old question, ask again unless the
current record explicitly carries a decision for the new revision. A changed
source requires fresh inspection. A resolved or deleted case leaves the
list. If another operator supplied an answer first, refresh the outstanding
obligation before dispatch. If the owner is unavailable, state which service
is required and retain the case. Never start a second owner from a client.

```agda
record Subject (pin : O.Pin) : Set where
  field row : O.Snapshot
        valid : O.SnapshotValid row
        exact : O.pinSnapshot row ≡ pin
        pending : O.Snapshot.reviewedRevision row < O.Snapshot.revision row

record SavedAnswer (pin : O.Pin) : Set where
  field recordedFor : O.Pin
        matches : recordedFor ≡ pin
        identity : UUID
        text : Text
        nonempty : Nonblank text

module Recovery (pin : O.Pin) where
  record Source : Set where
    constructor original
    field subject : Subject pin
          answers : List (SavedAnswer pin)

  record Inspection : Set where
    field source : Source
          active : Maybe Cause
          evidence : Evidence

    obligation : Cause
    obligation = classify active evidence

  data Entry : Set where selectedDefault explicitRetry : Entry
  data Request : Set where
    start : Source → Request
    blocked : Remedy → Request

  request : Entry → Cause → Source → Request
  request entry cause source with defaultAction cause
  ... | fresh = start source
  ... | other = blocked other

  route : Request → Maybe Owner.Work
  route (start _) = just (Owner.retry pin)
  route (blocked _) = nothing

  sameRetry : ∀ entry why source →
    request entry (delegated why) source ≡ start source
  sameRetry _ _ _ = refl

  handoffBelongsToOwner : ∀ entry why source →
    route (request entry (delegated why) source) ≡ just (Owner.retry pin)
  handoffBelongsToOwner _ _ _ = refl

  questionCannotBeSkipped : ∀ entry id need source →
    request entry (human id need) source ≡ blocked (answer id need)
  questionCannotBeSkipped _ _ _ _ = refl
```

## Wait, fail, leave or inspect a draft

The person can leave while waiting. Retire the request, release its resources
and discard late responses. On failure show the most recent actionable cause,
offer a fresh retry and permit leaving. Do not replace an existing hold with
a rejected message. A fresh attempt uses a new number even on the same
observation. If a genuinely new fact is needed during preparation, explain
it and move to provisional discussion. Draft preparation never saves a reply.

Suppose someone cancels the first request and immediately retries. A draft
arriving from the first request could look convincing. Keeping the latest
arrival would be easy but would revive a cancelled decision. Correlating
requests costs a generation number and protects the new draft. The owner’s
incarnation and worker slot checks also apply across restarts.

```agda
  data Phase : Set where
    inspecting waiting left : Phase
    failed : Text → Phase
    clarify : Decision.Need → Phase
    preview : Decision.Finding pin → Phase

  record Session : Set where
    constructor atTurn
    field number : ℕ
          phase : Phase

  data Reply : Set where
    problem : Text → Reply
    needFact : Decision.Need → Reply
    prepared : Decision.Finding pin → Reply

  result : Reply → Phase
  result (problem why) = failed why
  result (needFact need) = clarify need
  result (prepared finding) = preview finding

  receive : Session → ℕ → Reply → Session
  receive (atTurn n waiting) k reply with n ≟ k
  ... | yes _ = atTurn n (result reply)
  ... | no _ = atTurn n waiting
  receive s _ _ = s

  leave : Session → Session
  leave (atTurn n _) = atTurn n left

  selected : Entry → Inspection → Request
  selected entry case = request entry (Inspection.obligation case) (Inspection.source case)

  data Ready : Phase → Set where
    initial : Ready inspecting
    reconsider : ∀ why → Ready (failed why)

  data Begins (entry : Entry) (case : Inspection) : Session → Source → Session → Set where
    retry : ∀ n {phase} → Ready phase →
      selected entry case ≡ start (Inspection.source case) →
      Begins entry case (atTurn n phase) (Inspection.source case) (atTurn (suc n) waiting)

  freshDispatch : ∀ {entry case previous source next} →
    Begins entry case previous source next →
    source ≡ Inspection.source case ×
    (route (selected entry case) ≡ just (Owner.retry pin) ×
      Session.number next ≡ suc (Session.number previous))
  freshDispatch (retry n ready eligible) rewrite eligible = refl , refl , refl

  noRetryOverQuestion : ∀ {entry source id need history previous payload next} →
    Begins entry (record { source = source ; active = just (human id need)
                         ; evidence = history }) previous payload next →
    Data.Empty.⊥
  noRetryOverQuestion (retry n ready ())

  olderReplyIgnored : ∀ n k reply → n ≢ k →
    receive (atTurn n waiting) k reply ≡ atTurn n waiting
  olderReplyIgnored n k reply different with n ≟ k
  ... | yes equal = ⊥-elim (different equal)
  ... | no _ = refl

  leavingIsFinal : ∀ s k reply → receive (leave s) k reply ≡ leave s
  leavingIsFinal (atTurn n phase) _ _ = refl
```

## Save only what the person saw

Show the finding, evidence, uncertainty, proposed changes and anything that
would be displaced. The person can decline or leave the case pending. A
discussion can revise a proposal. Its next approval must refer to the new
displayed version. A request to save must carry the exact finding, require
the same live subject again and pass the ordinary transaction checks.

For example, viewing a proposed lesson about timeouts grants no authority to
publish a later lesson about authentication. Automatically saving the next
draft would save a confirmation step at the cost of changing the decision.
Binding the approval to the visible proposal can require another review after
a concurrent edit but prevents silent replacement.

If the save reply is lost, reopen the outcome by identity. A fresh read can
establish that the observation has been reviewed. Attributing that result
to this particular submission additionally requires its matching receipt.
Uncertainty cannot license a blind repeat. If the source changed, discard
the obsolete choice and explain the change. On restart, discard unsaved
drafts and reconstruct pending work and real questions from durable records.

```agda
  data Choice : Set where approve decline defer : Choice

  data Submit : Session → Choice → Decision.Finding pin → Set where
    commit : ∀ n finding → Subject pin →
      Submit (atTurn n (preview finding)) approve finding

  submissionRequiresPreview : ∀ {s choice finding} → Submit s choice finding →
    Session.phase s ≡ preview finding × choice ≡ approve
  submissionRequiresPreview (commit _ _ _) = refl , refl

  data Resolution : Set where
    inspectAgain restoreRead currentReview superseded : Resolution

  reconcile : O.Receipt pin → Resolution
  reconcile O.unavailable = restoreRead
  reconcile (O.malformed _) = restoreRead
  reconcile (O.found _ _ (O.pending _ _ _)) = inspectAgain
  reconcile (O.found _ _ (O.corrected _ _)) = superseded
  reconcile (O.found _ _ (O.confirmed _)) = currentReview

  confirmationRequired : ∀ row valid observed →
    reconcile (O.found row valid observed) ≡ currentReview → O.Ack pin row
  confirmationRequired row valid (O.confirmed receipt) _ = receipt
```

## An answer and a review have separate receipts

A question can accompany a saved finding. A person must still be able to
answer it when the source has no pending review. Use the displayed question
identity and the original source for the answer. If that question has been
replaced, refresh it and let the person decide again. A nonblank reply to
the current question can be sent to the owner. An empty reply leaves the
question open. Closing the window never supplies an answer.

An automatic review correctly records a test failure and asks
whether the test environment was intentionally restricted. The review is
already visible. Saving “yes” resolves that question. Only a separate
decision can change the published review. Requiring a pending review to
answer would strand the question. Treating the answer as authority to
rewrite the finding would hide an independent change.

A lost reply calls for an answer lookup by question identity. An observed
receipt must match both the displayed identity and the submitted text.
A report that the review succeeded gives neither fact. This check costs
a read after an interruption but prevents duplicate or misdirected answers.

```agda
import Mimir.JudgeRevisionPolicy as Policy
open import Mimir.Text using (nonblank)
open import Data.Bool using (true; false)

module Question (pin : O.Pin) (identity : UUID) (need : Decision.Need) where
  Receipt = Policy.AnswerReceipt pin (Decision.Need.question need) (Decision.Need.context need)

  data Input : Set where
    leave : Input
    respond : Text → Input

  data Action : Set where
    retain refresh : Action
    submit : UUID → Text → Action

  act : Maybe UUID → Input → Action
  act _ leave = retain
  act nothing (respond _) = refresh
  act (just current) (respond text) with identity ≟UUID current
  ... | no _ = refresh
  ... | yes _ with nonblank text
  ...   | false = retain
  ...   | true = submit identity text

```

A question can be replaced while its window stays open. Matching only its wording
would let a stale answer resolve the replacement. Read `wrongQuestion` alongside
`releasesOnlyQuestion` to see the distinction between recognizing an answer and
releasing the obligation to which it belongs.

```agda
  wrongQuestion : ∀ current text → identity ≢ current →
    act (just current) (respond text) ≡ refresh
  wrongQuestion current text changed with identity ≟UUID current
  ... | no _ = refl
  ... | yes same = ⊥-elim (changed same)

  data Saved (text : Text) : Receipt → Set where
    matched : ∀ receipt →
      Policy.AnswerReceipt.displayed receipt ≡ identity →
      Policy.AnswerReceipt.answer receipt ≡ text →
      Saved text receipt

  liveAnswer : ∀ {text receipt} → Saved text receipt →
    Policy.AnswerReceipt.live receipt ≡ identity × Policy.AnswerReceipt.answer receipt ≡ text
  liveAnswer (matched receipt displayed exact)
    rewrite Relation.Binary.PropositionalEquality.sym (Policy.AnswerReceipt.sameQuestion receipt) =
    displayed , exact

  releasesOnlyQuestion : ∀ {text receipt} → Saved text receipt →
    Policy.RemedyApplied pin (Policy.answerQuestion (Decision.Need.question need) (Decision.Need.context need))
  releasesOnlyQuestion (matched receipt _ _) = Policy.answerReceived receipt
```

## What belongs on the action list?

An answer can be stored while review is pending. For example, after saving
the date of an outage, a person can reopen the browser before the judge
restarts. Close the question and show a draft action if that review is
pending. Hide cases under automatic retry. The draft action has no question
reminder. A completed review needs no action after its question closes. Listing
every database row would simplify the query but offer a second answer or
intervention with no outstanding question. Keep a real open question even
if its accompanying review has been confirmed. The history tab shows all
attempts for the selected revision, newest first, so a second failure
cannot hide the cause of the first.

```agda
open import Data.Bool using (Bool; true; false)
```

Imagine reopening the case after saving the fact but before approving the proposal.
Repeating the question would waste the saved answer. Closing the case would hide an
outstanding decision. `answeredShowsOnlyPendingDraft` identifies the remaining
action when the review is still pending.

```agda
data Obligation : Set where
  openQuestion answered retryInProgress needsRepair : Obligation

showCase : Bool → Obligation → Bool
showCase _ openQuestion = true
showCase pending answered = pending
showCase _ retryInProgress = false
showCase pending needsRepair = pending

answeredShowsOnlyPendingDraft : ∀ pending → showCase pending answered ≡ pending
answeredShowsOnlyPendingDraft _ = refl
```
