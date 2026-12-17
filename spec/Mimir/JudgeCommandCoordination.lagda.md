# Judge server ownership and command routing

`mimir judge watch` registers the one judge endpoint on the machine and runs
the judge coordinator. Registration is atomic across all judge state paths
and configurations. A second invocation refuses while the endpoint is live
or draining, even if it supplies a different state directory or project. The
owner keeps its endpoint while waiting for PostgreSQL or a backend prerequisite.

The server's authorization scope includes its resolved state directory,
database identity, and project. Client requests must match that scope and
the live server incarnation. The transport must authenticate the local peer.
Its ownership and discovery mechanism is independent of the state path.

| Command | Live server | No server |
| --- | --- | --- |
| `judge watch` | Refuse immediately and report that a judge watcher already exists. | Claim the endpoint, subscribe, and scan. |
| Recovery action from `judge diagnose` or `judge repair` | Ask the server to inspect the pinned repair case, then send any chosen action. Prompt and edit on the client. | Refuse before reading or changing the case or prompting for input. |

Clients never start the server or claim the endpoint. A draining server
refuses new requests promptly. Read-only judge commands for local status can
continue reading their existing state files. The judge service keeps the
existing PostgreSQL revision checks and transactional write protocol.

An acceptance receipt means the named incarnation took responsibility for a
command. It does not confirm a review or a repair. A lost response is
inconclusive. Before resubmitting a write or an answer, inspect its durable
outcome through the existing database read operation.

## Handling work while attempts are active

The owner receives corrections, repair requests, configuration events, and
worker results while backend calls and storage I/O run outside the coordinator.
Incoming work never waits for the whole batch. A scan uses the existing
pending and repair eligibility rules and admits attempts only into free slots.
The watcher scans on startup and on pending-work notifications. Repeated scans
reuse ownership of an already-admitted revision.

Read the current database pin before taking a mutating repair action. A repair
prepared for a superseded source or review cannot authorize action on its
replacement. Retry retires any current attempt for the selected pin before
admitting a fresh one. A saved answer ends the question. For an unreviewed source it leaves
a durable hold for operator preparation, including between requests and
after a restart. Follow [answer ownership](JudgeRevisionPolicy.lagda.md#who-owns-the-review-after-an-answer). An explicit hold
release is also pinned to the current case. A user-supplied
corrected review follows the same admission, revision guards, and durable
readback as other publications. The client waits for user input outside the
owner. A corrected source is observed even at full capacity. It invalidates
older effects and requests cleanup without delaying other available work.

For configuration changes, preserve scope isolation. Changes within the
same database identity and project retire affected attempts through the
ordinary cleanup path, then rescan with the revised configuration. A scope
change drains the old owner before admitting work for the new scope. A
worker that loses authority cannot issue a publication. A publication that
was already forwarded follows the existing transaction and readback path.

## Restoring progress

See [operator recovery](OperatorRecovery.lagda.md) for the decisions and
[review admission](ReviewDecision.lagda.md) for the evaluator contract.
The owner handles retries. The client displays evidence, captures a decision
and submits only the authorized action. The owner rechecks the selected
source before accepting it. A background task and a conversation about
the same observation must obey the same ownership rules.

An invalid reply receives a correction and then a local error if still
invalid. A historical handoff returns to automatic review under [handoff recovery](HandoffRecovery.lagda.md). An explicit preparation already requested by a person remains draft-only. A host request cannot be
represented by asking a user question. Saved answers to genuine questions
remain available. A reply typed while discussing a proposal is provisional
until the person explicitly chooses an action. Never describe a saved
answer as a saved review.

## Interface obligations

The primary route is a list of held work. Expose it through
`mimir judge diagnose` in a terminal. Print a readable summary when output
is redirected. No personal decision is required to inspect a cause.
Each entry identifies the affected project, observation, revision, reason
and available action. Keep private attempt details behind inspection.

| Person's choice | Required behavior |
| --- | --- |
| Inspect the selection | Enter opens the cause. Tab switches to attempt history. Scrolling and returning to the list make no changes. |
| Explicit retry before reconciliation | Enter on its cause selects **Retry from original evidence**. Show progress. Require no answer, typed identifier or message. A direct retry for that case issues the same request. |
| Reconsider a failed preparation | Explain the current refusal. Enter starts the same kind of fresh preparation. Esc leaves the case pending. |
| Respond to a question | Show the specific question and context. Enter discusses the proposal. Ctrl-B saves nonblank text as the answer to the original outstanding question. A later question in the discussion never replaces the original recipient. Recheck the outstanding question before saving one. |
| Discuss a proposal | Preserve the preceding proposal and dialogue for that conversation. Show changed claims and effects. A new unanswered question suspends the prior offer. |
| Decide on a draft | Preview a fresh retry directly. F2 or Ctrl-D opens that decision from discussion. Ctrl-S confirms the exact preview. R declines. Esc leaves the confirmation without saving. |
| Leave | Cancel the outstanding local request, ignore late results and leave durable work intact. After a possible submission, reconcile before offering another write. |
| Inspect progress or private details | Status reports the last local snapshot. Diagnostics select the requested attempt, with a machine-readable form only on request. Neither supplies a review receipt. |

A list can change while someone is using it. After an action refresh from
authoritative state. Keep the selected identity if still present. Otherwise
show the next available selection or explain that no cases remain. If the
refresh fails, identify the stale view and refuse writes from it. A repair
that cannot start must state which prerequisite needs attention.

A person selects a still visible legacy case before reconciliation, inspects it and chooses retry. The
owner reports that another reviewer already finished. Close that stale
selection after readback. Never apply the retry to the next row.

Requiring a copied identifier and revision would disambiguate
the selection but introduces transcription errors. Binding the selected row
to its identity and revisions provides the same guard and requires refresh
when the list changes. A direct invocation remains useful in automation.

## Shutdown and recovery

The server closes admission before an orderly exit and settles its admitted
work. Release requires settled client replies and an empty worker pool.
Unexpected process exit invalidates the old incarnation when the endpoint
loses its owner. A later explicit `watch` can register a new incarnation.
Slot cleanup during a live process still requires the owned operation's
settlement.

A process can disappear with a database outcome still uncertain. The next
owner subscribes before scanning and uses fresh PostgreSQL readback for
pending work and for unresolved requests it receives. Endpoint ownership,
a completion message, and process exit supply no evidence of a database
commit. A verified commit needs no replay. A genuinely pending revision is
eligible only under the ordinary hold and retry policy.

[JudgeHostCoordination](JudgeHostCoordination.lagda.md) defines routing, incarnation
checks, draining, and the bridge to the worker-pool transitions. The host
binding must implement atomic mailbox registration, peer validation, receipt
delivery, and fair scheduling. [JudgeCoordination](JudgeCoordination.lagda.md)
defines ownership within the pool and the checks against stale responses.

A command issued while the watcher owns the endpoint reaches that
owner for admission.

Starting a second owner avoids routing but lets two schedulers
accept conflicting work.

Opening a saved case and sending a decision are separated by arbitrary human delay.
A report may have changed during that interval. The terminal therefore models a view
and an intent separately. Treat the displayed choice as evidence of what the user
saw, never as a guarantee that the record is still current.

```agda
{-# OPTIONS --safe #-}
module Mimir.JudgeCommandCoordination where

import Mimir.JudgeHostCoordination
import Mimir.OperatorRecovery as Recovery
import Data.Empty
import Mimir.ReviewDecision as Review
import Mimir.ReviewObservation as O
open import Data.Nat using (ℕ)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module Terminal (pin : O.Pin) where
  module R = Recovery.Recovery pin

  data View : Set where
    listed cause history : View
    discussing : Maybe (Review.Finding pin) → View
    confirming : Review.Finding pin → View

  data Key : Set where
    enter tab escape f2 ctrlD ctrlS ctrlB reject scroll : Key

  data Intent : Set where
    show : View → Intent
    close : Intent
    remedy : Recovery.Remedy → Intent
    decide : R.Choice → Review.Finding pin → Intent

  choose : Recovery.Cause → View → Key → Intent
  choose _ listed enter = show cause
  choose _ listed escape = close
  choose why cause enter = remedy (Recovery.defaultAction why)
  choose _ cause tab = show history
  choose _ history tab = show cause
  choose _ history escape = show cause
  choose (Recovery.human id need) (discussing _) ctrlB = remedy (Recovery.answer id need)
  choose _ (discussing (just offer)) f2 = show (confirming offer)
  choose _ (discussing (just offer)) ctrlD = show (confirming offer)
  choose _ (confirming offer) ctrlS = decide R.approve offer
  choose _ (confirming offer) reject = decide R.decline offer
  choose _ _ escape = show listed
  choose _ view _ = show view

  data Authorizes (case : R.Inspection) (view : View) (key : Key)
    (turn : ℕ) (offer : Review.Finding pin) : Set where
    confirmed : view ≡ confirming offer → choose (R.Inspection.obligation case) view key ≡ decide R.approve offer →
      R.Submit (R.atTurn turn (R.preview offer)) R.approve offer →
      Authorizes case view key turn offer

  visibleConfirmation : ∀ {case view key turn offer} → Authorizes case view key turn offer → view ≡ confirming offer
  visibleConfirmation (confirmed shown _ _) = shown

  enterInspects : ∀ why → choose why listed enter ≡ show cause
  enterInspects _ = refl

  handoffDefault : ∀ explanation →
    choose (Recovery.delegated explanation) cause enter ≡ remedy Recovery.fresh
  handoffDefault _ = refl

  questionDefault : ∀ id need →
    choose (Recovery.human id need) cause enter ≡ remedy (Recovery.answer id need)
  questionDefault _ _ = refl

  data Preparation (case : R.Inspection) (previous : R.Session)
    (source : R.Source) (next : R.Session) : Set where
    viaList : choose (R.Inspection.obligation case) cause enter ≡ remedy Recovery.fresh →
      R.Begins R.selectedDefault case previous source next →
      Preparation case previous source next
    directly : R.Begins R.explicitRetry case previous source next →
      Preparation case previous source next

  identicalSubject : ∀ {case previous source next} →
    Preparation case previous source next → source ≡ R.Inspection.source case
  identicalSubject (viaList _ (R.retry _ _ _)) = refl
  identicalSubject (directly (R.retry _ _ _)) = refl
```

## A refresh can withdraw permission

A selected case has a stable identity even when its position changes. Read
the selected subject again before continuing. A matching subject includes
both revisions. If the outstanding reason has changed, show the replacement
reason and require a new choice. If the read fails, keep the existing details
visible with a warning. A removed subject returns the person to the list.

For example, if an answer is saved elsewhere while a person is reading the
question, the same observation can still be pending. Comparing just its
revision would allow the answer to be sent twice. Checking the full selection
adds a read and sometimes costs another confirmation. It also stops a key
press from silently acting on a replacement question.

```agda
  data Refresh : Set where
    unavailable gone changedRevision : Refresh
    observed : R.Inspection → Refresh

  data MayContinue (seen : R.Inspection) : Refresh → Set where
    unchanged : MayContinue seen (observed seen)

  data Dispatch (seen : R.Inspection) (readback : Refresh) : Intent → Set where
    save : ∀ view key turn offer → MayContinue seen readback →
      Authorizes seen view key turn offer → Dispatch seen readback (decide R.approve offer)
    prepare : ∀ previous source next → MayContinue seen readback →
      Preparation seen previous source next → Dispatch seen readback (remedy Recovery.fresh)

  currentSelectionRequired : ∀ {seen readback intent} →
    Dispatch seen readback intent → readback ≡ observed seen
  currentSelectionRequired (save _ _ _ _ unchanged _) = refl
  currentSelectionRequired (prepare _ _ _ unchanged _) = refl
```

## When may a buffered key take effect?

The screen becomes current after a successful draw and flush. For example,
Ctrl-D and Ctrl-S can arrive in a single read. Redraw after Ctrl-D before
interpreting Ctrl-S. Draining the buffer first would let someone save a draft
whose confirmation they never saw. Dropping every buffered key would lose
input. A failed draw ends the session without dispatch. Saving the answer
and saving learning changes are distinct actions. A follow-up question
suspends approval but keeps the last draft available for discussion.

```agda
  data Display : Set where
    drawing visible : View → Display

  data InputStep : Display → Key → Intent → Set where
    interpreted : ∀ why view key → InputStep (visible view) key (choose why view key)

  noEarlyKey : ∀ view key action → InputStep (drawing view) key action → Data.Empty.⊥
  noEarlyKey view key action ()

  answerSeparate : ∀ id need offer →
    choose (Recovery.human id need) (discussing offer) ctrlB ≡ remedy (Recovery.answer id need)
  answerSeparate id need offer = refl
```

## Editing a rejected assessment

Use the last rejected submission for the selected revision. Show the evidence
and target for each invalid assessment. A procedure describes what to do. It
cannot stand in for a belief about what is true. For example, if two assessments
refer to the same observation and the first targets a procedure, removing it
leaves the other assessment intact. If it was the only assessment of a
statement from that observation, mark the source unresolved and explain
which statement lost coverage. Preserve the statement for later review.

The operator can also choose a project belief by its displayed text and
number. Keeping the identity behind the number avoids confusing equal texts.
Picking the closest text automatically would risk attributing evidence to
another claim. Discarding all assessments would lose valid work. Visit the
remaining targets in order and preview the complete change. Cancellation,
end of input and an invalid choice never authorize a submission. Approval
refers to that preview and uses the same selection check as other drafts.

```agda
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.All using (All)
open import Relation.Nullary using (¬_)

module Historical {Target Evidence Item Source : Set}
  (valid projectBelief : Target → Set)
  (mentions : Evidence → Item → Set) (origin : Item → Source) where

  record Entry : Set where
    constructor entry
    field target : Target
          evidence : Evidence

  -- A choice affects one position. The prefix and suffix retain order.
  data Edit : List Entry → List Entry → Set where
    replace : ∀ before after old new body →
      ¬ valid old → projectBelief new → valid new →
      Edit (before ++ entry old body ∷ after) (before ++ entry new body ∷ after)
    remove : ∀ before after old body →
      ¬ valid old → Edit (before ++ entry old body ∷ after) (before ++ after)

  Covered : List Entry → Item → Set
  Covered entries item = Any (λ e → mentions (Entry.evidence e) item) entries

  data Lost (before after : List Entry) : Source → Set where
    lastReference : ∀ item → Covered before item → ¬ Covered after item →
      Lost before after (origin item)

  retainedReference : ∀ {before after source} →
    (∀ item → origin item ≡ source → Covered before item → Covered after item) →
    ¬ Lost before after source
  retainedReference keep (lastReference item had missing) = missing (keep item refl had)

```

Consider two successive drafts. A generic yes could refer to either proposal.
`Submit` ties approval to a preview and `approvedExactly` recovers that connection
from the submission. This protects the identity of the displayed choice. The storage
layer must still check its revisions.

```agda
  data Preview (original : List Entry) : List Entry → Set where
    first : ∀ {edited} → Edit original edited → Preview original edited
    more : ∀ {edited next} → Preview original edited → Edit edited next → Preview original next

  data Submit (original displayed : List Entry) : List Entry → Set where
    approvePreview : Preview original displayed → All (λ e → valid (Entry.target e)) displayed →
      Submit original displayed displayed

  approvedExactly : ∀ {original displayed submitted} →
    Submit original displayed submitted → submitted ≡ displayed
  approvedExactly (approvePreview _ _) = refl
```
