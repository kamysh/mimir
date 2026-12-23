# What happens to a failed review

A queue entry identifies an experience and its source revision. Starting a
turn means reading that revision again and preparing a new review. A failed
attempt contributes its observed cause. Its draft, subprocess and conversation
are never required to start the next turn.

The database decides whether there is anything left to repair. A saved review
ends the turn. A changed source is eligible as a new revision. When Mimir
cannot read the result, it must restore the read before submitting another
write or telling someone that the review failed.

An unexplained exit gets a fresh turn behind the work already ready. If the
fresh attempt also fails, a provider recovery signal takes precedence. In its
absence the operator gets an immediate email with the cause and a choice
they can act on. A request for an actual human decision goes directly to
the operator. A hold belongs to its exact source revision.

When queued revision two has been superseded by three, the old
assessment cannot approve three.

Using the newest source automatically saves a turn but applies
reasoning to unseen material.

## The difference between ending work and accepting a result

End a rejected attempt locally. A pending observation can remain unreviewed
after that attempt ends. For example, changing an invalid field name to a
different invalid name exhausts the same correction allowance. Retrying
forever could block other work. Opening a question would make a person
responsible for repairing the evaluator. A local failure preserves the
observation for later reconsideration without inventing a decision.

Only a person can own an answerable question. A question about the meaning
of an observation may survive a confirmed review. A host request never does.
Keeping every message would preserve more detail but would create false
obligations. The choice type therefore has no recipient selector for answers.

There are three independent questions after a failure. Which revision still needs
work? Who has the next decision? Is there anything useful to send by mail? A single
failed flag would make the same incident authorize a retry, an interruption and a
reminder. The policy keeps those decisions distinct. Start with the evidence that
selects a remedy, then follow the receipts that discharge it.

```agda
{-# OPTIONS --safe #-}
module Mimir.JudgeRevisionPolicy where

open import Data.String using (toList)
open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Bool.ListAction using (any)
import Data.Integer.Properties as Integer
open import Relation.Nullary using (does)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Data.Empty using (⊥)
import Data.Product
import Data.Sum
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Mimir.Text using (Text; Nonblank)
import Mimir.ReviewObservation as O
open import Mimir.Validation using (Fault)
import Mimir.AgentInteraction as Interaction

data Turn : Set where first fresh : Turn

data Signal : Set where
  providerAvailable : Signal
  resetAt : ℕ → Signal

-- Choices refer to the selected review, or to the service that failed.
data Choice : Set where
  editReview chooseBackend restoreClient restoreReadAccess : Text → Choice
  answerQuestion : Text → Text → Choice

data Obstacle : Set where
  backendUnavailable : Text → Obstacle
  invalidReply : Text → Obstacle
  oversizedInput : Text → Obstacle
  modelStopped : Text → Maybe Signal → Obstacle
  toolStopped noSubmission : Text → Obstacle
  userDecision : Text → Obstacle
  questionPending : Interaction.Audience → Text → Text → Obstacle

data Next : Set where
  finished : Next  -- the attempt ends. Only readback can count a review.
  readAgain : Next
  enqueueFresh : Next
  onProvider : Signal → Next
  correctBackend : Text → Next
  askOperator : Choice → Next

pending : Turn → Obstacle → Next
pending _ (backendUnavailable detail) = correctBackend detail
pending _ (userDecision detail) = askOperator (editReview detail)
pending _ (invalidReply _) = finished
pending _ (questionPending Interaction.host _ _) = finished
pending _ (questionPending Interaction.user question context) = askOperator (answerQuestion question context)
pending _ (oversizedInput detail) = askOperator (editReview detail)
pending _ (modelStopped detail (just signal)) = onProvider signal
pending first (modelStopped detail nothing) = enqueueFresh
pending fresh (modelStopped detail nothing) = askOperator (chooseBackend detail)
pending first (toolStopped detail) = enqueueFresh
pending fresh (toolStopped detail) = askOperator (restoreClient detail)
pending first (noSubmission detail) = enqueueFresh
pending fresh (noSubmission detail) = askOperator (editReview detail)

invalidReplyNeverOpensCase : ∀ turn detail → pending turn (invalidReply detail) ≡ finished
invalidReplyNeverOpensCase _ _ = refl

hostRequestNeverAsksPerson : ∀ turn request context →
  pending turn (questionPending Interaction.host request context) ≡ finished
hostRequestNeverAsksPerson _ _ _ = refl

afterRead : ∀ {selected} → Turn → Obstacle → O.Receipt selected → Next
afterRead turn obstacle O.unavailable = readAgain
afterRead turn obstacle (O.malformed fault) = askOperator (restoreReadAccess (Fault.explanation fault))
afterRead turn obstacle (O.found source valid (O.pending identity revision missing)) = pending turn obstacle
afterRead turn obstacle (O.found source valid (O.corrected identity change)) = finished
afterRead turn (questionPending Interaction.user question context) (O.found source valid (O.confirmed acknowledgement)) =
  askOperator (answerQuestion question context)
afterRead turn obstacle (O.found source valid (O.confirmed acknowledgement)) = finished

confirmedReviewKeepsQuestion : ∀ chosen turn question context source valid acknowledgement →
  afterRead {selected = chosen} turn (questionPending Interaction.user question context)
    (O.found source valid (O.confirmed acknowledgement)) ≡
  askOperator (answerQuestion question context)
confirmedReviewKeepsQuestion chosen turn question context source valid acknowledgement = refl

-- A failed turn goes behind every entry already waiting. New arrivals
-- join the same end. No sorting of experience IDs is involved.
data Task : Set where
  prepare verifySource : Task
  verifyOutcome : Obstacle → Task

record Entry : Set where
  constructor job
  field selected : O.Pin; turn : Turn; task : Task

entry : O.Pin → Turn → Entry
entry selected turn = job selected turn prepare

data CaseWriteError : Set where
  disconnected refused : Text → CaseWriteError

-- An ordinary scan may discover more work to run before a fresh attempt.
-- A pinned turn already belongs to that finite queue.
data Selection : Set where
  scanQueue : Selection
  runEntry : Entry → Selection

-- The repair command presents the cause together with the choice. Restoring
-- a shared service can release several cases on the same change notification.
instructions : Choice → Text
instructions (editReview detail) = detail ++ toList ". Open the held review to prepare a draft from the original evidence. Inspect it before saving."
instructions (chooseBackend detail) = detail ++ toList ". Choose an available judge backend or restore the configured account in judge repair."
instructions (restoreClient detail) = detail ++ toList ". Restore the configured MCP client or select a compatible client in judge repair."
instructions (restoreReadAccess detail) = detail ++ toList ". Restore access to the identified source, then verify its current revision in judge repair."
instructions (answerQuestion question context) =
  question ++ toList "\nContext: " ++ context ++
  toList "\nOpen judge diagnose to answer this question. Mimir keeps the answer with this source. You do not need to write a review."

record Case : Set where
  constructor repair
  field selected : O.Pin; choice : Choice

-- The action is tied to the case's own pin. Only the matching remedy opens
-- it again. Reviewing or changing the source also retires the old hold.
-- Older hosts could stop before delivering a correction, or refuse a valid
-- explanation request. Evidence that the corrected host handles that exact
-- obstruction releases the hold after rereading its still-pending source.
```

## A judge searches in bounded steps

A reporter can submit a proposal in a project with thousands of beliefs.
Asking for every match can exceed the MCP response limit before the judge
has read a single item. A retry from scratch can repeat the identical mistake.
The judge host therefore bounds query_learning_context, query_document and
query_relevant before sending them. Other MCP clients keep their public
semantics. Five is a starting count, chosen because the two incident queries
each fit at five. It cannot bound the size of an individual document.

A smaller positive request stays smaller. Zero or an invalid argument goes
back for correction. For a structured result_too_large refusal naming this
search, halve the count, rounding down. Five becomes two and then one.
Keep the same project, context and tool. At one, return the intact refusal
so the judge can change its question. Never truncate JSON or treat a refusal
as an empty search. This costs at most two extra reads. It avoids retrying
a write whose outcome might be unknown.

The MCP error flag alone says nothing about the cause. Decode the payload
first. Forward needs_input and needs_correction on reads. An unknown error
remains a tool failure. Writes still require their own confirmation protocol.
The type of a retry below carries only a search, never a publication.

```agda
module JudgeSearch where
  open import Data.Nat using (suc; _<_; _≤_; z≤n; s≤s)

  data Read : Set where learning document relevant : Read
  data Size : Set where one two three four five : Size
  count : Size → ℕ
  count one = 1
  count two = 2
  count three = 3
  count four = 4
  count five = 5

  start : Maybe ℕ → Maybe Size
  start nothing = just five
  start (just 0) = nothing
  start (just 1) = just one
  start (just 2) = just two
  start (just 3) = just three
  start (just 4) = just four
  start (just _) = just five

  bounded : ∀ s → 1 ≤ count s Data.Product.× count s ≤ 5
  bounded one = s≤s z≤n Data.Product., s≤s z≤n
  bounded two = s≤s z≤n Data.Product., s≤s (s≤s z≤n)
  bounded three = s≤s z≤n Data.Product., s≤s (s≤s (s≤s z≤n))
  bounded four = s≤s z≤n Data.Product., s≤s (s≤s (s≤s (s≤s z≤n)))
  bounded five = s≤s z≤n Data.Product., s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))

  smaller : Size → Maybe Size
  smaller one = nothing
  smaller two = just one
  smaller three = just one
  smaller four = just two
  smaller five = just two

  decreases : ∀ s {t} → smaller s ≡ just t → count t < count s
  decreases one ()
  decreases two refl = s≤s (s≤s z≤n)
  decreases three refl = s≤s (s≤s z≤n)
  decreases four refl = s≤s (s≤s (s≤s z≤n))
  decreases five refl = s≤s (s≤s (s≤s z≤n))

  data Reply : Set where
    matchingOversize success correction needsInput unknownError : Reply
  data SearchStep : Set where
    retryRead : Read → Text → Text → Size → SearchStep
    deliver : Reply → SearchStep
    toolFailure : SearchStep

  step : Read → Text → Text → Size → Reply → SearchStep
  step r p q s matchingOversize with smaller s
  ... | just t = retryRead r p q t
  ... | nothing = deliver matchingOversize
  step _ _ _ _ unknownError = toolFailure
  step _ _ _ _ reply = deliver reply

  narrowInsteadOfLoop : ∀ r p q s → smaller s ≡ nothing →
    step r p q s matchingOversize ≡ deliver matchingOversize
  narrowInsteadOfLoop r p q s stop rewrite stop = refl

  sameSearch : ∀ r p q s t → smaller s ≡ just t →
    step r p q s matchingOversize ≡ retryRead r p q t
  sameSearch r p q s t advance rewrite advance = refl
```

## Recover a previously blocked search

Older clients erased the error body. A generic failure by itself does not
prove that a search was too large. Authorize a fresh bounded attempt only
for an unreviewed current revision with a restore-client hold and a final
matching pair of search request and old unclassified error. Require a valid
project and context, and an absent limit or a count above five. Never replay
the transcript as a command. Keep the hold until the new outcome is known.
New unknown failures carry a different diagnosis, so this exception cannot
reopen them repeatedly. A subsequent event invalidates the earlier pair.

```agda
module SearchRecovery where
  open JudgeSearch using (Read)
  data Event : Set where
    unrestricted : Read → Event
    oldFailure : Read → Event
    unrelated : Event

  matches : Read → Read → Bool
  matches JudgeSearch.learning JudgeSearch.learning = true
  matches JudgeSearch.document JudgeSearch.document = true
  matches JudgeSearch.relevant JudgeSearch.relevant = true
  matches _ _ = false

  eligible : List Event → Bool
  eligible (a ∷ b ∷ c ∷ xs) = eligible (b ∷ c ∷ xs)
  eligible (unrestricted r ∷ oldFailure t ∷ []) = matches r t
  eligible _ = false

  finalPair : ∀ xs r t →
    eligible (xs ++ (unrestricted r ∷ oldFailure t ∷ [])) ≡ matches r t
  finalPair [] r t = refl
  finalPair (x ∷ []) r t = refl
  finalPair (x ∷ y ∷ []) r t = refl
  finalPair (x ∷ y ∷ z ∷ xs) r t = finalPair (y ∷ z ∷ xs) r t
```

The last two events of the latest attempt for the pending revision decide
whether a fixed handler can retry it. A rejected explanation read with a
valid UUID and omitted limit is one example. If another event follows that
rejection the failure may have another cause. Searching for a matching pair
anywhere in history would release unrelated cases. Keep an unrecognised
event in its original position, even when it cannot be decoded.

```agda
data Argument : Set where absent invalid : Argument; number : ℕ → Argument
data TraceEvent : Set where
  automaticCorrection rejectedReview otherEvent : TraceEvent
  explanationRequest : Maybe UUID → Argument → Argument → TraceEvent
  invalidExplainLimit missingExplainOffset : TraceEvent

validOffset : Argument → Bool
validOffset invalid = false
validOffset _ = true

validExplain : Maybe UUID → Argument → Argument → Bool
validExplain nothing _ _ = false
validExplain (just _) absent offset = validOffset offset
validExplain (just _) (number (Data.Nat.suc _)) offset = validOffset offset
validExplain _ _ _ = false

restored : List TraceEvent → Bool
restored (a ∷ b ∷ c ∷ rest) = restored (b ∷ c ∷ rest)
restored (automaticCorrection ∷ rejectedReview ∷ []) = true
restored (explanationRequest id limit offset ∷ invalidExplainLimit ∷ []) = validExplain id limit offset
restored (explanationRequest id limit offset ∷ missingExplainOffset ∷ []) = validExplain id limit offset
restored _ = false

record RestoredValidation : Set where
  field latest : List TraceEvent
        acceptedSuffix : restored latest ≡ true

laterEventPreventsRelease : ∀ history → restored (history ++ (otherEvent ∷ [])) ≡ false
laterEventPreventsRelease [] = refl
laterEventPreventsRelease (a ∷ []) = lastPair a
  where
  lastPair : ∀ e → restored (e ∷ otherEvent ∷ []) ≡ false
  lastPair automaticCorrection = refl
  lastPair rejectedReview = refl
  lastPair otherEvent = refl
  lastPair (explanationRequest _ _ _) = refl
  lastPair invalidExplainLimit = refl
  lastPair missingExplainOffset = refl
laterEventPreventsRelease (a ∷ b ∷ []) = laterEventPreventsRelease (b ∷ [])
laterEventPreventsRelease (a ∷ b ∷ c ∷ rest) = laterEventPreventsRelease (b ∷ c ∷ rest)

```

## Which question does an answer resolve?

The issuer supplies a stable question identifier. A redisplay reuses it.
A newly opened question receives a fresh identifier even if its words
were used before. Check the selected source, current question identifier,
question, context and previous answers together when saving. Refuse an
empty answer. Only a successful save releases the corresponding question
and cancels its reminders. Closing a dialog or starting a save has no effect.

A person begins answering “Was this planned?” while another
operator replaces the question. It is later asked again with the same
wording. The first window still addresses the withdrawn question. Comparing
only the text would accept an obsolete answer. Checking the question
identifier costs one additional comparison. Checking prior answers as well
prevents overwriting an intervening reply. A question can follow a confirmed
review, so answering it must not require the observation to be unreviewed.

```agda
record AnswerReceipt (chosen : O.Pin) (question context : Text) : Set where
  field
    current : O.Snapshot
    valid : O.SnapshotValid current
    sameSubject : O.IdentityMatches chosen current
    sameSource : O.Snapshot.revision current ≡ O.Pin.sourceRevision chosen
    displayed live : UUID
    sameQuestion : displayed ≡ live
    currentQuestion currentContext : Text
    sameText : currentQuestion ≡ question
    sameContext : currentContext ≡ context
    earlier stored : List (Data.Product._×_ UUID Text)
    unchanged : earlier ≡ stored
    answer : Text
    meaningful : Nonblank answer
    resulting : List (Data.Product._×_ UUID Text)
    appended : resulting ≡ stored ++ Data.Product._,_ live answer ∷ []

replacedQuestionCannotAccept : ∀ {chosen question context}
  (receipt : AnswerReceipt chosen question context) →
  AnswerReceipt.displayed receipt ≢ AnswerReceipt.live receipt → ⊥
replacedQuestionCannotAccept receipt changed = changed (AnswerReceipt.sameQuestion receipt)

```

## Who owns the review after an answer?

The operator keeps control of a pending review. Saving an answer changes
what the operator can do next, from answering to preparing a draft. It
never gives the background judge permission to publish. This applies to
previously saved answers whose case still identifies the answered question.
A released host request has no current question identity. Its earlier answers
remain evidence for automatic review under [handoff recovery](HandoffRecovery.lagda.md).
Holding every record with an answer would strand those old requests again. The database case carries the answer, so
there is no second flag to clear or lease to expire.

For example, a person answers “use the recorded check”. The watcher may
scan before the save, between the save and the draft request, or after a
restart. In each case exclude that observation from automatic work.
Keep unrelated work eligible. The question reminder ends with the answer.
List the pending draft in diagnosis without asking the question again.
Both line input and Ctrl-B continue to preparation. If the client exits,
reopening the case prepares from the stored evidence and answers. A
question asked after publication ends with its answer and needs no draft.

Automatic resumption would reduce clicks, but could publish before a person
sees the proposal. An in-memory reservation also loses the decision on
restart. Retaining the case costs an explicit approval and allows a person
to leave the draft pending indefinitely. A fresh question replaces the
answered question while preserving earlier answers. A cancelled or failed
preparation grants no permission to publish. A changed or missing case
invalidates the old request. Read the current state and never reuse an old
approval on a replacement. Only approval of the displayed proposal or an
explicit corrected review can authorize a write under the revision guards.

The following model is scoped to a genuine question. The selection includes
the project, observation, both revisions, question identity and answer history.
An answer transition requires the current selection and a validated nonblank
answer. The list of interruptions covers any number and ordering of pending
scans, client exits and watcher restarts while the selection stays current.
A changed selection must be inspected again.

```agda
module AfterAnswer (Selection Answer : Set) where
  data Stage : Set where
    unheld : Stage
    asking : Selection → Stage
    awaitingDraft : Selection → Answer → Stage
    finished : Stage

  data Interruption : Set where
    scan disconnect restart : Interruption

  saveAnswer : Selection → Answer → Bool → Stage
  saveAnswer s a true = finished
  saveAnswer s a false = awaitingDraft s a

  -- Decode an answer record with no open dialogue. A released request
  -- retains history but no question ID. A completed source always wins.
```

Work through a restart with an unanswered question, then with a saved answer. The
same unreviewed source first needs a person and later needs a draft. Marking it
eligible as soon as an answer exists would let the watcher take the decision back
from the operator. `restore` gives the source status priority over the old reason.
`scan`, `mail` and `visible` then project different consequences from one phase.

| Observation on restart | Phase | Queue and communication |
| --- | --- | --- |
| Superseded source | discard | Forget the case and withdraw mail |
| Complete with a human question | followup | Hold for an answer without redoing the review |
| Unreviewed with a saved answer | draft | Keep visible and held, with quiet mail |
| Unreviewed with an old handoff | release | Withdraw the obsolete request before running |
| Unreviewed with incomplete evidence | inspectOnly | Retain for inspection without reminders |

```agda
  restore : Maybe Selection → Answer → Bool → Stage
  restore nothing _ true = finished
  restore nothing _ false = unheld
  restore (just s) a reviewed = saveAnswer s a reviewed

  data Permission : Set where
    automaticReview respond openDraft noWork : Permission

  next : Stage → Permission
  next unheld = automaticReview
  next (asking _) = respond
  next (awaitingDraft _ _) = openDraft
  next finished = noWork

  automatic : Stage → Bool
  automatic unheld = true
  automatic _ = false

  releasedIsEligible : ∀ a → automatic (restore nothing a false) ≡ true
  releasedIsEligible a = refl

  identifiedIsPreserved : ∀ s a reviewed → restore (just s) a reviewed ≡ saveAnswer s a reviewed
  identifiedIsPreserved s a reviewed = refl

  -- The scan is a read of the durable record. Client-local drafts
  -- disappear on disconnect or restart and confer no authority here.

  reload : Interruption → Stage → Stage
  reload scan s = s
  reload disconnect s = s
  reload restart s = s

  resume : List Interruption → Stage → Stage
  resume [] s = s
  resume (i ∷ is) s = resume is (reload i s)

  preservesOwnership : ∀ is s → resume is s ≡ s
  preservesOwnership [] s = refl
  preservesOwnership (scan ∷ is) s = preservesOwnership is s
  preservesOwnership (restart ∷ is) s = preservesOwnership is s
  preservesOwnership (disconnect ∷ is) s = preservesOwnership is s

  excludedAcrossAnswer : ∀ before after s a reviewed →
    automatic (resume before (asking s)) ≡
    automatic (resume after (saveAnswer s a reviewed))
  excludedAcrossAnswer before after s a reviewed
    rewrite preservesOwnership before (asking s)
          | preservesOwnership after (saveAnswer s a reviewed) with reviewed
  ... | true = refl
  ... | false = refl

  pendingNeedsDraft : ∀ is s a →
    next (resume is (saveAnswer s a false)) ≡ openDraft
  pendingNeedsDraft is s a rewrite preservesOwnership is (saveAnswer s a false) = refl

  completedStaysClosed : ∀ is s a →
    next (resume is (saveAnswer s a true)) ≡ noWork
  completedStaysClosed is s a rewrite preservesOwnership is finished = refl

  cannotResumeAutomatically : ∀ is s a reviewed →
    automatic (resume is (saveAnswer s a reviewed)) ≡ false
  cannotResumeAutomatically is s a reviewed
    rewrite preservesOwnership is (saveAnswer s a reviewed) with reviewed
  ... | true = refl
  ... | false = refl

  data Prepare (seen : Stage) : Stage → Set where
    current : ∀ {s a} → seen ≡ awaitingDraft s a → Prepare seen (awaitingDraft s a)

  refusesReplacement : ∀ {seen live} → seen ≢ live → Prepare seen live → ⊥
  refusesReplacement different (current equal) = different equal

  canReopen : ∀ is s a → Prepare (awaitingDraft s a) (resume is (saveAnswer s a false))
  canReopen is s a rewrite preservesOwnership is (saveAnswer s a false) = current refl

  data Result : Set where
    cancelled failed proposed : Result
    askAgain : Selection → Result

  -- Even a successful draft leaves the durable case in place until
  -- the separate approval and readback rules above have succeeded.
  afterPreparation : Selection → Answer → Result → Stage
  afterPreparation s a (askAgain replacement) = asking replacement
  afterPreparation s a _ = awaitingDraft s a

  remainsHeld : ∀ is s a result →
    automatic (resume is (afterPreparation s a result)) ≡ false
  remainsHeld is s a result
    rewrite preservesOwnership is (afterPreparation s a result) with result
  ... | cancelled = refl
  ... | failed = refl
  ... | proposed = refl
  ... | askAgain _ = refl
```

## How much evidence travels in one request?

A search can return several megabytes. Two successful searches used to put
both complete replies into every subsequent request. Retrying the same
conversation repeats the overflow. Changing accounts cannot shrink it.

Keep the original successful evidence read in the attempt. Return JSON
unchanged through 16384 encoded bytes. Above that, give the judge the first
4096 Unicode characters of compact JSON, the total page count and an
attempt-local result number. The judge can request any zero-based page
using read_evidence_page with result and page. For example, page 1 starts
at character 4096, even if that character takes four bytes. These fragments
are partial evidence. An unseen suffix cannot justify a claim of absence.
Prefer a narrower search when relevant. Fixed character pages keep UTF-8
intact and support direct access. Splitting by row would leave a single
large row unbounded. Dropping the tail would make evidence inaccessible.

A page lookup never contacts the store. Unknown numbers return a read error.
Only previously admitted results in this attempt can be read. Forget the
index when the attempt ends. Keep original evidence in the diagnostic
record under the usual failure policy. Never abbreviate a submission or
a validation response to make it fit.

```agda
module EvidenceWindow where
  open import Data.Nat using (_≤ᵇ_; _*_)
  open import Data.List using (take; drop)
  open import Data.List.Properties using (take++drop≡id)
  open import Data.Nat using (zero; suc; _+_; _<ᵇ_)
  open import Data.Nat.DivMod using (_div_)
  open import Data.List using (length)
  open import Data.Bool using (not; _∨_)
  open import Mimir.SourceReview using (_≟Text_)
  open import Data.Fin using (Fin)
  open import Data.Vec using (Vec) renaming (lookup to atIndex)

  inline : ℕ → Bool
  inline bytes = bytes ≤ᵇ 16384

  page : ℕ → Text → Text
  page i source = take 4096 (drop (i * 4096) source)

  data ResultKind : Set where
    evidenceRead correction requestInput submission pageReply readError : ResultKind

  pageable : ResultKind → ℕ → Bool
  pageable evidenceRead bytes = not (inline bytes)
  pageable _ _ = false

  data View : Set where
    unchanged : Text → View
    fragment : ℕ → ℕ → ℕ → Text → View
    badResult badPage : View

  Cache = List Text

  offered : Cache → Bool
  offered [] = false
  offered (_ ∷ _) = true

  fetch : Cache → ℕ → Maybe Text
  fetch [] _ = nothing
  fetch (b ∷ bs) zero = just b
  fetch (b ∷ bs) (suc i) = fetch bs i

  lookupPage : Cache → ℕ → ℕ → View
  lookupPage cache key i with fetch cache key
  ... | nothing = badResult
  ... | just text with (i * 4096) <ᵇ length text
  ...   | false = badPage
  ...   | true = fragment key i ((length text + 4095) div 4096) (page i text)

  present : Cache → ResultKind → ℕ → Text → Data.Product._×_ Cache View
  present cache kind bytes text with pageable kind bytes
  ... | false = Data.Product._,_ cache (unchanged text)
  ... | true = Data.Product._,_ (cache ++ text ∷ []) (lookupPage (cache ++ text ∷ []) (length cache) 0)

  newAttempt : Cache → Cache
  newAttempt _ = []

  noCarry : ∀ old key i → lookupPage (newAttempt old) key i ≡ badResult
  noCarry _ _ _ = refl

  correctionIntact : ∀ cache bytes text →
    present cache correction bytes text ≡ Data.Product._,_ cache (unchanged text)
  correctionIntact _ _ _ = refl

  read : ∀ {n} → Vec Text n → Fin n → ℕ → Text
  read cache key i = page i (atIndex cache key)

  preservesSuffix : ∀ {n} (cache : Vec Text n) key i →
    read cache key i ++ drop 4096 (drop (i * 4096) (atIndex cache key))
      ≡ drop (i * 4096) (atIndex cache key)
  preservesSuffix cache key i = take++drop≡id 4096 (drop (i * 4096) (atIndex cache key))
```

A pinned source and earlier conversation must survive in full. For example,
a two-megabyte source accepted by an API must still reach it. A local byte
ceiling would reject that valid request and would not predict the provider's
token budget. Instead, page evidence before it enters history. Keep every
page already shown. Many small results or the source itself can still
exceed a provider limit. An explicit input-length refusal goes straight to
review editing after pending readback. For example a large pinned source
can be reviewed manually without changing provider settings. Never infer
an input limit from exit status alone.

A provider refusal is HTTP 413, a recognized error code or a complete
diagnostic after trimming, ASCII case folding and removing a final period.
Read code or type from the error object and use its message when no code
is present. Compare a failed process stream as a single diagnostic. For
example, “maximum context length was not exceeded” leaves a backend
failure alone. Searching for words anywhere would also match quoted
prompts. Unknown formats stay unclassified until their meaning is known.

Only successful evidence is pageable. A request for input, correction,
error, submission or fragment cannot justify reopening even if its JSON
is large. Count bytes of compact JSON for the decision and Unicode
characters for the page boundaries. The cache is reset on a new attempt.
Offer `read_evidence_page` only after insertion. Its two required arguments
are nonnegative integer result and page, with no extra fields.

A historical backend case qualifies for fresh review only when its latest
attempt on the current pending revision ended with an explicit input-size
failure after a read large enough to page. The original record survives
until readback. A new failure takes the current route, so a repeated size
failure cannot authorize another automatic release. Unrelated provider
errors remain deferred. This extra check avoids rerunning all backend
failures on each restart.

```agda
  data Diagnostic : Set where
    http413 : Diagnostic
    code message : Text → Diagnostic
    unrelated : Diagnostic

  codeMatch : Text → Bool
  codeMatch t = does (t ≟Text toList "input_too_large") ∨ does (t ≟Text toList "context_length_exceeded")

  sizeRefusal : Diagnostic → Bool
  sizeRefusal http413 = true
  sizeRefusal (code t) = codeMatch t
  sizeRefusal (message t) = codeMatch t ∨ does (t ≟Text toList "input exceeds the maximum length") ∨
    does (t ≟Text toList "prompt is too long") ∨ does (t ≟Text toList "maximum context length exceeded")
  sizeRefusal unrelated = false

  data Prior : Set where
    resultBytes : ResultKind → ℕ → Prior
    other : Prior

  changedRead : Prior → Bool
  changedRead (resultBytes kind size) = pageable kind size
  changedRead other = false

  record SizeRecovery : Set where
    field
      terminal : Diagnostic
      earlier : List Prior
      explicit : sizeRefusal terminal ≡ true
      changedInput : any changedRead earlier ≡ true

  correctionCannotRelease : ∀ bytes → changedRead (resultBytes correction bytes) ≡ false
  correctionCannotRelease _ = refl

  reopen : Bool → Bool → Bool → Bool
  reopen backend terminalSize largeRead = backend ∧ terminalSize ∧ largeRead

  unrelatedStaysDeferred : ∀ backend largeRead → reopen backend false largeRead ≡ false
  unrelatedStaysDeferred false _ = refl
  unrelatedStaysDeferred true _ = refl

  overflowNeedsNoBackendChange : ∀ turn detail →
    pending turn (oversizedInput detail) ≡ askOperator (editReview detail)
  overflowNeedsNoBackendChange _ _ = refl
```

```agda
data RemedyApplied (chosen : O.Pin) : Choice → Set where
  answerReceived : ∀ {question context} → AnswerReceipt chosen question context →
    RemedyApplied chosen (answerQuestion question context)
  reviewed : ∀ {detail row} → O.SnapshotValid row → O.Ack chosen row → RemedyApplied chosen (editReview detail)
  smallerInput : ∀ {detail row} → O.SnapshotValid row → O.IdentityMatches chosen row →
    O.StillDeferred (O.deferred (O.Pin.identity chosen) (O.Pin.sourceRevision chosen)) row →
    EvidenceWindow.SizeRecovery → RemedyApplied chosen (chooseBackend detail)
  backendReady : ∀ {detail} → RemedyApplied chosen (chooseBackend detail)
  clientReady : ∀ {detail} → RemedyApplied chosen (restoreClient detail)
  readable : ∀ {detail row} → O.SnapshotValid row → O.IdentityMatches chosen row →
    RemedyApplied chosen (restoreReadAccess detail)
  handlerRestored : ∀ {detail row} → O.SnapshotValid row → O.IdentityMatches chosen row →
    O.StillDeferred (O.deferred (O.Pin.identity chosen) (O.Pin.sourceRevision chosen)) row →
    RestoredValidation → RemedyApplied chosen (editReview detail)

data CaseState (problem : Case) : Set where
  unresolved : CaseState problem
  remedyApplied : RemedyApplied (Case.selected problem) (Case.choice problem) → CaseState problem

-- PostgreSQL rechecks the pin when registering the case. A racing save,
-- source edit or deletion cannot create a stale request for a decision.
data Ordinary : Choice → Set where
  reviewCase : ∀ detail → Ordinary (editReview detail)
  backendCase : ∀ detail → Ordinary (chooseBackend detail)
  clientCase : ∀ detail → Ordinary (restoreClient detail)
  accessCase : ∀ detail → Ordinary (restoreReadAccess detail)

questionNeedsItsOwnIdentity : ∀ question context → Ordinary (answerQuestion question context) → ⊥
questionNeedsItsOwnIdentity _ _ ()

```

A decision to open a case can race with a completed review. `Publication` is indexed
by the case under consideration, so each constructor records what justifies its
disposition. A rescue needs an acknowledgement for the selected pin. A superseding
observation changes which revision deserves attention. Neither event is evidence
that a person supplied an answer.

```agda
data Publication (problem : Case) : Set where
  openedQuestion : UUID → ∀ question context row →
    Case.choice problem ≡ answerQuestion question context →
    O.SnapshotValid row → O.IdentityMatches (Case.selected problem) row →
    O.Snapshot.revision row ≡ O.Pin.sourceRevision (Case.selected problem) → Publication problem
  opened : Ordinary (Case.choice problem) → ∀ row → O.SnapshotValid row → O.IdentityMatches (Case.selected problem) row →
    O.StillDeferred (O.deferred (O.Pin.identity (Case.selected problem))
      (O.Pin.sourceRevision (Case.selected problem))) row → Publication problem
  verificationNeeded : ∀ detail → Case.choice problem ≡ restoreReadAccess detail → Publication problem
  rescued : ∀ row → O.SnapshotValid row → O.Ack (Case.selected problem) row → Publication problem
  superseded : ∀ row → O.SnapshotValid row → O.IdentityMatches (Case.selected problem) row →
    (O.Snapshot.revision row ≡ O.Pin.sourceRevision (Case.selected problem) → ⊥) → Publication problem
  removed : Publication problem

held : O.Pin → List O.Deferred → Bool
held chosen = any (λ d → does (O.Pin.identity chosen ≟UUID O.Deferred.identity d) ∧
  does (O.Pin.sourceRevision chosen Integer.≟ O.Deferred.revision d))

record ObservedCase : Set where
  constructor observedCase
  field problem : Case; state : CaseState problem

module Ownership = AfterAnswer O.Pin Text

retain : O.Pin → List O.Deferred → List O.Deferred
retain chosen rest = O.deferred (O.Pin.identity chosen) (O.Pin.sourceRevision chosen) ∷ rest

wasReviewed : ∀ {chosen question context} → AnswerReceipt chosen question context → Bool
wasReviewed receipt = does (O.Snapshot.reviewedRevision row Integer.≟ O.Snapshot.revision row)
  where row = AnswerReceipt.current receipt

applyRemedy : ∀ {chosen choice} → RemedyApplied chosen choice → List O.Deferred → List O.Deferred
applyRemedy {chosen} (answerReceived receipt) rest
  with Ownership.next (Ownership.saveAnswer chosen (AnswerReceipt.answer receipt) (wasReviewed receipt))
... | Ownership.openDraft = retain chosen rest
... | _ = rest
applyRemedy (reviewed _ _) rest = rest
applyRemedy (smallerInput _ _ _ _) rest = rest
applyRemedy backendReady rest = rest
applyRemedy clientReady rest = rest
applyRemedy (readable _ _) rest = rest
applyRemedy (handlerRestored _ _ _ _) rest = rest

exclusions : List ObservedCase → List O.Deferred
exclusions [] = []
exclusions (observedCase problem unresolved ∷ rest) =
  retain (Case.selected problem) (exclusions rest)
exclusions (observedCase problem (remedyApplied evidence) ∷ rest) =
  applyRemedy evidence (exclusions rest)

pendingAnswerKeepsExclusion : ∀ chosen question context
  (receipt : AnswerReceipt chosen question context) rest → wasReviewed receipt ≡ false →
  exclusions (observedCase (repair chosen (answerQuestion question context))
    (remedyApplied (answerReceived receipt)) ∷ rest) ≡ retain chosen (exclusions rest)
pendingAnswerKeepsExclusion chosen question context receipt rest pendingProof
  rewrite pendingProof = refl

completedAnswerReleasesExclusion : ∀ chosen question context
  (receipt : AnswerReceipt chosen question context) rest → wasReviewed receipt ≡ true →
  exclusions (observedCase (repair chosen (answerQuestion question context))
    (remedyApplied (answerReceived receipt)) ∷ rest) ≡ exclusions rest
completedAnswerReleasesExclusion chosen question context receipt rest doneProof
  rewrite doneProof = refl

restoredHandlerReleasesPendingCase : ∀ chosen detail row valid identity pending repaired rest →
  exclusions (observedCase (repair chosen (editReview detail))
    (remedyApplied (handlerRestored {row = row} valid identity pending repaired)) ∷ rest) ≡ exclusions rest
restoredHandlerReleasesPendingCase chosen detail row valid identity pending repaired rest = refl

```

A fresh turn belongs behind the work already waiting. Sending it to the front makes
repeated failures expensive for every other observation. `BeforeTurn` records the
prefix ahead of the selected entry. `freshBehindWaiting` and `appendPreservesTurn`
explain why adding later arrivals need not cost this entry its place. This ordering
result assumes the queue is actually serviced.

```agda
requeue : List Entry → Entry → List Entry
requeue waiting item = waiting ++ item ∷ []

data BeforeTurn (selected : Entry) : List Entry → List Entry → Set where
  here : ∀ later → BeforeTurn selected [] (selected ∷ later)
  ahead : ∀ item {waiting queue} → BeforeTurn selected waiting queue →
    BeforeTurn selected (item ∷ waiting) (item ∷ queue)

freshBehindWaiting : ∀ waiting selected arrivals →
  BeforeTurn selected waiting (requeue waiting selected ++ arrivals)
freshBehindWaiting [] selected arrivals = here arrivals
freshBehindWaiting (item ∷ waiting) selected arrivals = ahead item (freshBehindWaiting waiting selected arrivals)

appendPreservesTurn : ∀ {selected waiting queue} → BeforeTurn selected waiting queue →
  ∀ arrivals → BeforeTurn selected waiting (queue ++ arrivals)
appendPreservesTurn (here later) arrivals = here (later ++ arrivals)
appendPreservesTurn (ahead item order) arrivals = ahead item (appendPreservesTurn order arrivals)
```


## One decision for a review

A case belongs to one observation and one source revision. Rebuild its phase
from the current database row whenever the watcher scans, an operator opens
the case or an effect is about to start. The input includes the current review
revision and the whole outstanding case for the selection check. An unavailable
read authorizes no new effect. Inspect again after reconnecting. Neither a
report nor a notification grants authority. The coordinator still owns all
admission and settlement under [command coordination](JudgeCommandCoordination.lagda.md).

For example, a watcher sees a human question. A person saves an answer while
the watcher checks another observation. Both scans exclude the first review.
Only the first scan can send a question reminder. After the answer, the same
entry offers a draft. Closing the window leaves the answer available. Saving
the approved draft removes that action. A new question about the completed
review can still be answered, without creating a second review.

A single flag such as “needs attention” cannot distinguish a quiet draft from
an automatic retry. Separate flags in each client let a scan contradict the
browser. Instead derive a phase from durable facts, with independent views for
scanning, operator actions and delivery. This costs a read at each authority
boundary. It avoids another mutable status column and keeps old databases usable.

### Read a stored case

Decode only known historic host requests and missing findings using
[handoff recovery](HandoffRecovery.lagda.md). Keep a human question with its
stable identifier. No current dialogue, saved answers and a question identifier
mean an operator draft. History without a question identifier is evidence for
the released automatic attempt. Incomplete question records grant no answer or
automatic publication. Show them for inspection and allow an explicit corrected
review on the current revision. Never send a fabricated question.

A newer source supersedes every old task. A completed review keeps only a
genuine outstanding question. Recognized handoffs on a pending source are
withdrawn and released with earlier evidence preserved. A verified restoration
of the relevant handler can release a missing finding, review correction or
backend failure. A restoration never displaces a human question or draft.
Check the latest matching diagnostic before granting that release. A failure
to read it is an unavailable read. General account and tool problems keep
their own verification actions.

```agda
module Lifecycle where
  data Source : Set where
    superseded complete unreviewed : Source

  data Reason : Set where
    noCase human saved history handoff missingFinding correction
      backendFailure clientFailure readFailure incomplete : Reason

  data Phase : Set where
    discard closed release automatic followup question draft retry edit
      backend client access inspectOnly : Phase

  restore : Source → Reason → Bool → Phase
  restore superseded _ _ = discard
  restore complete human _ = followup
  restore complete _ _ = closed
  restore unreviewed noCase _ = automatic
  restore unreviewed human _ = question
  restore unreviewed saved _ = draft
  restore unreviewed history _ = automatic
  restore unreviewed handoff _ = release
  restore unreviewed missingFinding true = automatic
  restore unreviewed missingFinding false = retry
  restore unreviewed correction true = automatic
  restore unreviewed correction false = edit
  restore unreviewed backendFailure true = automatic
  restore unreviewed backendFailure false = backend
  restore unreviewed clientFailure true = automatic
  restore unreviewed clientFailure false = client
  restore unreviewed readFailure _ = access
  restore unreviewed incomplete _ = inspectOnly

  data Mail : Set where
    withdraw quiet remind : Mail

  data Scan : Set where
    forget settle withdrawThenRun eligible hold : Scan

  scan : Phase → Scan
  scan discard = forget
  scan closed = settle
  scan release = withdrawThenRun
  scan automatic = eligible
  scan _ = hold

  mail : Phase → Mail
  mail discard = withdraw
  mail release = withdraw
  mail automatic = quiet
  mail closed = quiet
  mail draft = quiet
  mail inspectOnly = quiet
  mail _ = remind

  visible : Phase → Bool
  visible phase with scan phase
  ... | hold = true
  ... | _ = false

  savedAlwaysHeld : ∀ restored → scan (restore unreviewed saved restored) ≡ hold
  savedAlwaysHeld restored = refl

  quietDraftStillVisible : ∀ restored →
    Data.Product._×_ (mail (restore unreviewed saved restored) ≡ quiet)
                     (visible (restore unreviewed saved restored) ≡ true)
  quietDraftStillVisible restored = Data.Product._,_ refl refl

  supersededNeverRuns : ∀ reason restored → scan (restore superseded reason restored) ≡ forget
  supersededNeverRuns _ _ = refl
```

### How does the operator enter the workflow?

A person can open the same missing finding to ask questions or to request
a fresh proposal. The browser labels the entry **Handoff** and sends an
explicit retry when the person selects that action. Direct terminal repair
without the retry flag opens discussion. For example, asking which evidence
is missing must leave room to type before the model starts. Always starting
a retry would save one key but would skip that choice. A saved answer opens
a **Draft** immediately because the person already supplied the extra
evidence. A follow-up on a completed review accepts only an answer. A
service problem opens the relevant settings and verification prompt.
An unavailable action returns to inspection. Scripted input supplies an
answer when required and then requests preparation, and an explicit review
file uses the separate guarded submission path.

### Which requests may proceed?

A watcher may publish only through ordinary admission for an eligible source.
It must complete withdrawal before running a released case. Humans can ask
for a draft or supply a corrected review. A discussion stays provisional. A
retry before handoff withdrawal is draft-only. A draft requested after an
answer may raise a new durable question. A preparation failure leaves the
answered action in place. A verification request can check a repaired service.
All other requests are refused. A follow-up on a completed source can only
record an answer. The selection comparison includes both revisions, project,
case and question. Nonblank input, exact approval and readback remain required
by [operator recovery](OperatorRecovery.lagda.md).

A worker reports one source revision. A correction supersedes its previous
selection. With no confirmation and no new record, keep the previous action.
A replacement repair record starts a new obligation. Restore its phase from
the record and replace only the action for that observation and revision.
If the result is a new question, it goes to the user. The notification
identity includes that question's identifier. Apply the
[report update](JudgeStatusProtocol.lagda.md#which-action-survives-a-worker-result)
before computing whether the operator is needed.

An answer receipt replaces the human question with a draft or closes the
follow-up. An approved submission stays pending until confirmed. If a worker
confirms and raises a fresh question, keep only the new question. A changed
source withdraws the old selection. A failed read retains the previous case
without authorizing a retry. On restart use the same restoration function.
This keeps a client crash between commands equivalent to leaving the draft
pending. Assuming an interrupted command succeeded could lose the answer.
Repeating an unconfirmed submission could publish twice.

```agda
  data Opening : Set where
    conversation preview lineAnswer serviceCheck inspect deny : Opening

  opening : Phase → Bool → Opening
  opening retry true = preview
  opening release true = preview
  opening _ true = deny
  opening retry false = conversation
  opening release false = conversation
  opening edit false = conversation
  opening question false = conversation
  opening followup false = lineAnswer
  opening draft false = preview
  opening backend false = serviceCheck
  opening client false = serviceCheck
  opening access false = serviceCheck
  opening _ false = inspect

  retryRequiresEligibleCase : ∀ phase → opening phase true ≡ preview →
    Data.Sum._⊎_ (phase ≡ retry) (phase ≡ release)
  retryRequiresEligibleCase retry _ = Data.Sum.inj₁ refl
  retryRequiresEligibleCase release _ = Data.Sum.inj₂ refl

  data Request : Set where
    background answer discuss prepare submit : Request

  data Effect : Set where
    refuse runAutomatic recordAnswer provisional prepareAnswered verifyService publish : Effect

```

The same keystroke can mean different things depending on the case. Preparing a
draft after an answer uses `prepareAnswered`. Preparing after a backend failure
first requires `verifyService`. The final refusal case covers every unlisted
combination. `dispatch` adds the current-selection check outside that table so even
a request normally permitted in this phase can be stale.

An admitted `publish` is permission to attempt the checked operation. A successful
receipt drives `advance`. Treating those two moments as one would lose the draft
after a failed save. Compare `failedPreparationKeepsOwner` with
`answerAgreesWithRestart` to check that live handling and reopening agree.

```agda
  admit : Phase → Request → Effect
  admit automatic background = runAutomatic
  admit question answer = recordAnswer
  admit followup answer = recordAnswer
  admit question discuss = provisional
  admit draft discuss = provisional
  admit retry discuss = provisional
  admit edit discuss = provisional
  admit release discuss = provisional
  admit draft prepare = prepareAnswered
  admit retry prepare = provisional
  admit release prepare = provisional
  admit backend prepare = verifyService
  admit client prepare = verifyService
  admit access prepare = verifyService
  admit edit prepare = provisional
  admit question submit = publish
  admit draft submit = publish
  admit retry submit = publish
  admit edit submit = publish
  admit release submit = publish
  admit backend submit = publish
  admit client submit = publish
  admit access submit = publish
  admit inspectOnly submit = publish
  admit _ _ = refuse

  dispatch : Bool → Phase → Request → Effect
  dispatch false _ _ = refuse
  dispatch true phase request = admit phase request

  staleRefused : ∀ phase request → dispatch false phase request ≡ refuse
  staleRefused _ _ = refl

  onlyAutomaticRuns : ∀ phase → admit phase background ≡ runAutomatic → phase ≡ automatic
  onlyAutomaticRuns automatic _ = refl

  onlyQuestionsAccept : ∀ phase → admit phase answer ≡ recordAnswer →
    Data.Sum._⊎_ (phase ≡ question) (phase ≡ followup)
  onlyQuestionsAccept question _ = Data.Sum.inj₁ refl
  onlyQuestionsAccept followup _ = Data.Sum.inj₂ refl

  data Receipt : Set where
    answered confirmed confirmedWithQuestion newQuestion unchanged replaced : Receipt

  advance : Phase → Receipt → Phase
  advance _ replaced = discard
  advance question answered = draft
  advance followup answered = closed
  advance p answered = p
  advance _ confirmed = closed
  advance _ confirmedWithQuestion = followup
  advance _ newQuestion = question
  advance p unchanged = p

  answerAgreesWithRestart : ∀ restored →
    advance (restore unreviewed human restored) answered ≡ restore unreviewed saved restored
  answerAgreesWithRestart _ = refl

  confirmedQuestionNeedsNoPublication : ∀ phase →
    admit (advance phase confirmedWithQuestion) submit ≡ refuse
  confirmedQuestionNeedsNoPublication _ = refl

  failedPreparationKeepsOwner : ∀ phase → advance phase unchanged ≡ phase
  failedPreparationKeepsOwner _ = refl

  -- A new database record replaces the old action on an unconfirmed
  -- attempt. An absent record is no evidence of a change.
  replacementPhase : Phase → Maybe Reason → Phase
  replacementPhase p nothing = advance p unchanged
  replacementPhase p (just reason) = restore unreviewed reason false

  replacementQuestionAgrees : ∀ p →
    replacementPhase p (just human) ≡ advance p newQuestion
  replacementQuestionAgrees _ = refl
```
