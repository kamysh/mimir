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

## Design choice

Mimir owns persistence. A judge supplies its assessment, asks for permitted
evidence or identifies a specific decision that requires a person. Check the
entire response before acting. Give a precise correction once, then report a
protocol error if correction fails. A stored handoff from an older version can be
retried from the evidence.

**Example.** When queued revision two has been superseded by three, the old
assessment cannot approve three.

**Tradeoffs.** Using the newest source automatically saves a turn but applies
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

## Formal specification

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

**Example.** A person begins answering “Was this planned?” while another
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

exclusions : List ObservedCase → List O.Deferred
exclusions [] = []
exclusions (observedCase problem unresolved ∷ rest) =
  O.deferred (O.Pin.identity chosen) (O.Pin.sourceRevision chosen) ∷ exclusions rest
  where chosen = Case.selected problem
exclusions (observedCase problem (remedyApplied evidence) ∷ rest) = exclusions rest

remedyReleasesCase : ∀ problem evidence rest →
  exclusions (observedCase problem (remedyApplied evidence) ∷ rest) ≡ exclusions rest
remedyReleasesCase problem evidence rest = refl

answerReleasesQuestion : ∀ chosen question context answer rest →
  exclusions (observedCase (repair chosen (answerQuestion question context))
    (remedyApplied (answerReceived answer)) ∷ rest) ≡ exclusions rest
answerReleasesQuestion chosen question context answer rest = refl

restoredHandlerReleasesPendingCase : ∀ chosen detail row valid identity pending repaired rest →
  exclusions (observedCase (repair chosen (editReview detail))
    (remedyApplied (handlerRestored {row = row} valid identity pending repaired)) ∷ rest) ≡ exclusions rest
restoredHandlerReleasesPendingCase chosen detail row valid identity pending repaired rest = refl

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

