# What can happen during one attempt?

Mimir owns persistence. A judge supplies its assessment, asks for permitted
evidence or identifies a specific decision that requires a person. Check the
entire response before acting. Give a precise correction once, then report a
protocol error if correction fails. A stored handoff from an older version must be automatically
retried from the evidence under [handoff recovery](HandoffRecovery.lagda.md).

A request for another evidence page keeps the attempt open. It
supplies no review to persist.

Ending at every reply simplifies the loop but prevents the judge
from using requested evidence.

## Refusing a whole turn

A review followed by a malformed request would be dangerous to execute one
message at a time. The first message could change a belief before the error
becomes visible. Check the complete shape first, then run the permitted
actions in order. This postpones the first useful read but makes a bad
suffix harmless. Validate changing facts again under the transaction lock.

Mimir adds the subject, source revision, prior review revision and reviewer.
For example, a model cannot redirect a finding by including a different
experience in its changes. Trusting an echoed identifier is convenient for
a general tool runner but gives the model authority to select the target.
Here the host creates the submission and the application checks it again.

A correction belongs to the whole attempt at producing a valid turn. A
bad recipient followed by an invalid field ends that correction. Counting
only repeated identical errors would let alternating mistakes run forever.
A validated new turn restores the correction allowance for the next turn.

## Scope before evidence

A batch can be well formed and still refer to another project. Suppose the
first request asks for local evidence and the second asks for a private
claim elsewhere. Before executing the first requested operation, check
every request. Resolving ownership may itself require a private lookup.
These lookups supply validation evidence only. Do not send their contents
to the evaluator. Repeat checks at dispatch because the data can change.

A single pass saves lookups but might release part of a refused batch.
Caching an earlier decision through a project change would expose stale
authority. A failure to read the ownership record is a service problem.
A known scope violation uses the same correction budget as a malformed field.

If the source changes during publication, discard its queued follow-up.
For example, a question about a retracted observation has no authority on
the replacement. Continuing the old queue would preserve conversation at
the cost of asking an obsolete question. Confirmation of the same source
still requires delivery of the remaining question.

## Who can supply what is missing?

Classify the requested information before accepting a question, even when
it follows a finding. This is a private assessment of the question in the
context of the selected observation. It has no write or delivery authority.
The evaluator's choice of recipient is insufficient evidence. Verifying a
save is Mimir’s job. Classifying the intent of arbitrary text remains an
external judgment. If the distinction cannot be established, ask for a
clearer decision under the ordinary correction rule.

For example, a request to approve a change to an operational policy can
require a person. A request to confirm that Mimir saved a review requires
readback. Forwarding both to the person would be quicker to implement but
would reopen the handoff loop under a different recipient name.

An evaluator turn crosses two boundaries. First the host decides whether the message
makes sense for this pinned task. Only then can it invoke a service. This ordering
matters when the model requests a valid read and also delegates the save. Executing
a prefix would spend resources on a turn that cannot be accepted. Follow the work
record to see which parts of the attempt survive correction.

```agda
{-# OPTIONS --safe #-}
-- One selected revision. Database readback confirms a review.
module Mimir.JudgeRevision where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Bool.ListAction using (any)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Mimir.UUIDGroups using (UUID)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.String using (String; toList)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)
open import Mimir.Bits using (Byte)
import Mimir.Effects as Effects
import Mimir.JudgeRevisionPolicy as Policy
import Mimir.JudgeScopedTools as Scoped
import Mimir.ReviewObservation as Observation
import Mimir.BatchReport as Batch
import Mimir.JudgeStateRecords as Records
import Mimir.JudgeBatchReadback as Readback
import Mimir.SourceFailure as Source
import Mimir.StructuredValue as V
import Mimir.PublicEncoding as Encoding
import Mimir.StandardLibrary as Conversion
import Mimir.Validation as Validation
import Mimir.FaultWire as FaultWire
import Data.Nat as Natural
import Mimir.ExperienceSchema as Experience
import Mimir.AgentInteraction as Interaction
import Mimir.ReviewEvidence as EvidenceIndex
import Mimir.QuestionAdmission as Questions
import Data.Empty
import Mimir.JudgeTools as Tools
import Mimir.ToolCatalog as Catalog
open import Mimir.Text using (nonblank)

module R = Records.Over UUID

-- JSON rendering and error display provide correction details.
record Display : Set where
  field json : V.Value → Text; bytes : V.Value → List Byte
        fault : Validation.Fault → Text
        evidenceGuidance : List EvidenceIndex.Entry → Text

record Error : Set where
  constructor error
  field detail : Text; source : Maybe Source.Failure

data Answer : Set where
  response : ∀ raw messages → Interaction.decodeResponse raw ≡ inj₂ messages → Answer
  invalidResponse : ∀ raw failure → Interaction.decodeResponse raw ≡ inj₁ failure → Answer
  backendError : Error → Answer
  backendUnavailable : Error → Answer
  providerWaiting : Error → Policy.Signal → Answer

data CorrectionKey : Set where
  plain : Text → CorrectionKey
  structured : Validation.Fault → CorrectionKey

samePath : List Validation.Segment → List Validation.Segment → Bool
samePath [] [] = true
samePath (Validation.fieldKey a ∷ xs) (Validation.fieldKey b ∷ ys) =
  does (a ≟Text b) ∧ samePath xs ys
samePath (Validation.index a ∷ xs) (Validation.index b ∷ ys) = (a Natural.≡ᵇ b) ∧ samePath xs ys
samePath _ _ = false

sameKey : CorrectionKey → CorrectionKey → Bool
sameKey (plain a) (plain b) = does (a ≟Text b)
sameKey (structured a) (structured b) =
  samePath (Validation.path a) (Validation.path b) ∧
  does (FaultWire.codeName (Validation.code a) ≟Text FaultWire.codeName (Validation.code b)) ∧
  does (Validation.explanation a ≟Text Validation.explanation b)
sameKey _ _ = false

record Rejection : Set where
  constructor rejection
  field name detail : Text; source : Maybe Source.Failure
        attempted : Maybe (V.Value × Validation.Fault)

-- The answer belongs to the exact recipient, question and context that were
-- issued. It supplies information; it is never evidence of task completion.
record Information (selected : Observation.Pin) (recipient : Interaction.Audience) (question context : Text) : Set where
  constructor information
  field answer evidence : Text

feedback : String → Text → String → V.Value
feedback kind message guidance = Encoding.object
  (("error" , V.string (toList kind)) ∷ ("message" , V.string message) ∷
   ("guidance" , V.string (toList guidance)) ∷ [])

candidateFeedback : V.Value
candidateFeedback = Encoding.object
  (("error" , V.string (toList "candidate_key_conflict")) ∷
   ("guidance" , V.string (toList "A candidate key from an earlier review has a different declaration. Inspect experience_history. Reuse a key only with its exact original kind and declaration; use a new key for a revised claim.")) ∷ [])

-- Only the review tool is available in the final submission request. The
-- model may also send a typed question through the dialogue.
conclusionTool : Text → Bool
conclusionTool name = does (name ≟Text toList "review_experience")

module Run (conversion : Conversion.Contract) (format : Encoding.Formatting)
  (display : Display) (selected : Observation.Snapshot) where

  module Scope = Scoped.For conversion format selected
  pin = Observation.pinSnapshot selected
  identity = Observation.Pin.identity pin
  interactionPrompt : Interaction.Prompt
  interactionPrompt = Interaction.prepared Interaction.jsonAdapter
    (toList "Review the pinned experience. Obtain an answer when support or information is missing. " ++
      Display.evidenceGuidance display (EvidenceIndex.entries (Observation.Snapshot.experience selected)))

  record Work : Set where
    constructor work
    field report : R.Report; sentCorrections : List (Text × CorrectionKey); last : Maybe V.Value; lastRejection : Maybe Rejection
          submissionRequested concluding : Bool
          lastCompletionClaim : Maybe Text
          pendingMessages : List Interaction.Message
          correctingReply : Bool

  data Settlement : Set where
    reviewed : ∀ row → Observation.SnapshotValid row → Observation.Ack pin row → Settlement
    superseded : ∀ row → Observation.SnapshotValid row → Observation.IdentityMatches pin row →
      Observation.Snapshot.revision row ≢ Observation.Pin.sourceRevision pin → Settlement

  record Outcome : Set where
    constructor outcome
    field report : R.Report; resolution : Settlement ⊎ Policy.Obstacle

    obstacle : Maybe Policy.Obstacle
    obstacle with resolution
    ... | inj₁ evidence = nothing
    ... | inj₂ problem = just problem

  successfulOutcomeHasEvidence : ∀ result → Outcome.obstacle result ≡ nothing → Settlement
  successfulOutcomeHasEvidence (outcome report (inj₁ evidence)) completed = evidence
  successfulOutcomeHasEvidence (outcome report (inj₂ problem)) ()

  data Effect : Set where
    nextModel : Interaction.Prompt → Maybe V.Value → Effect
    answerQuestion : Interaction.Audience → Text → Text → Effect
    deliverExplanation : Text → Effect
    hostTool : Scoped.Effect → Effect
    stopTool releaseBackend : Effect
    observe : Effect
    clock : Effect

  Reply : Effect → Set
  Reply (nextModel prompt last) = Answer
  Reply (answerQuestion recipient question context) = Error ⊎ Maybe (Information pin recipient question context)
  Reply (deliverExplanation reasoning) = Error ⊎ ⊤
  Reply (hostTool request) = Scoped.Reply request
  Reply stopTool = ⊤
  Reply releaseBackend = ⊤
  Reply observe = Error ⊎ Maybe Observation.Snapshot
  Reply clock = Maybe ℕ
  module P = Effects.Protocol Effect Reply
  open P

  data State : Set where
    loop : Work → State
    correcting : Work → V.Value → State
    executing : Script State → State
    finished : Outcome → State

  fromScoped : ∀ {A} → Scoped.P.Script A → Script A
  fromScoped (Scoped.P.done value) = done value
  fromScoped (Scoped.P.ask request next) = ask (hostTool request) (λ reply → fromScoped (next reply))

  firstDiagnostic : Work → Text → Text → Maybe Source.Failure → Script Work
  firstDiagnostic w name detail source with R.Report.diagnostic (Work.report w)
  ... | just _ = done (record w { report = R.captureSource source (Work.report w) })
  ... | nothing = ask clock (λ observed → done (record w
    { report = record (R.captureSource source (Work.report w))
      { diagnostic = just (R.newDiagnostic observed identity name detail) } }))

  closeAttempt : Script State → Script State
  closeAttempt next = ask stopTool (λ _ → ask releaseBackend (λ _ → next))

  afterCleanup : Work → Policy.Obstacle → String → Error → Script State
  afterCleanup w obstacle reason failure = done (finished (outcome
    (record (R.captureSource (Error.source failure) (Work.report w))
      { blockReason = just (toList reason) ; failureDetail = just (Error.detail failure) })
    (inj₂ obstacle)))

  interrupted : Work → Policy.Obstacle → String → Error → Script State
  interrupted w obstacle reason failure = closeAttempt (afterCleanup w obstacle reason failure)

  endsAfterCleanup : ∀ w obstacle reason problem events result →
    Runs (interrupted w obstacle reason problem) events result →
    events ≡ ((stopTool , tt) ∷ (releaseBackend , tt) ∷ [])
  endsAfterCleanup w obstacle reason problem ._ result
    (replied _ _ tt (replied _ _ tt (returned _))) = refl

  settled : Work → Settlement → Script State
  settled w evidence@(superseded _ _ _ _) = done (finished (outcome (Work.report w) (inj₁ evidence)))
  settled w evidence@(reviewed _ _ _) with Work.pendingMessages w
  ... | [] = done (finished (outcome (Work.report w) (inj₁ evidence)))
  ... | _ ∷ _ = done (loop w)

  pendingMessagesPreventCompletion : ∀ w row valid confirmation message rest →
    Work.pendingMessages w ≡ message ∷ rest →
    settled w (reviewed row valid confirmation) ≡ done (loop w)
  pendingMessagesPreventCompletion w row valid confirmation message rest pending rewrite pending = refl

  sourceCorrectionRetiresQueue : ∀ w row valid same changed →
    settled w (superseded row valid same changed) ≡
      done (finished (outcome (Work.report w) (inj₁ (superseded row valid same changed))))
  sourceCorrectionRetiresQueue _ _ _ _ _ = refl

  sourceError : String → V.Value → Validation.Fault → Error
  sourceError stage value failure = error (Source.display source) (just source)
    where source = Source.Current.input conversion (toList stage) (Display.bytes display value) (Display.fault display failure)

  scopedError : Scoped.Failure → Error
  scopedError (Scoped.rejected detail) = error detail nothing
  scopedError (Scoped.needsUserDecision detail) = error detail nothing
  scopedError (Scoped.invalidResponse detail) = error detail nothing
  scopedError (Scoped.transport detail) = error detail nothing
  scopedError (Scoped.sourceFailure source) = error (Source.display source) (just source)
  scopedError (Scoped.application detail) = error detail nothing
  scopedError (Scoped.candidateConflict detail) = error detail nothing
  scopedError (Scoped.malformedReview value failure) = sourceError "invalid review arguments" value failure
  scopedError (Scoped.malformedState value failure) = sourceError "invalid experience state" value failure
  scopedError (Scoped.undeclared args fault) = error (Display.fault display fault) nothing
  scopedError (Scoped.invalidReviewSchema failure) = error (Display.fault display failure ++ toList ". " ++
    Display.evidenceGuidance display (EvidenceIndex.entries (Observation.Snapshot.experience selected))) nothing

  rejectionMessage : Scoped.Failure → Maybe Text
  rejectionMessage (Scoped.rejected detail) = just detail
  -- An application error does not prove that the arguments were invalid.
  rejectionMessage (Scoped.application _) = nothing
  rejectionMessage (Scoped.malformedReview value failure) = just (Display.fault display failure)
  rejectionMessage (Scoped.undeclared args fault) = just (Display.fault display fault)
  rejectionMessage (Scoped.invalidReviewSchema failure) = just (Error.detail (scopedError (Scoped.invalidReviewSchema failure)))
  rejectionMessage _ = nothing

  readbackUnavailable : Work → Error → Script State
  readbackUnavailable w failure =
    firstDiagnostic w (toList "review readback") (Error.detail failure) (Error.source failure) >>= λ recorded →
    interrupted recorded (Policy.toolStopped (Error.detail failure)) "tool_error" failure

  afterObservation : Work → Reply observe → Script State
  afterObservation w (inj₁ failure) = readbackUnavailable w failure
  afterObservation w (inj₂ snapshot) with Observation.observe pin snapshot
  ... | Observation.unavailable = readbackUnavailable w (error (toList "Review readback unavailable") nothing)
  ... | Observation.malformed failure = readbackUnavailable w (error (Display.fault display failure) nothing)
  ... | Observation.found _ _ (Observation.pending _ _ _) = done (loop w)
  ... | Observation.found row valid (Observation.confirmed acknowledgement) =
    settled w (reviewed row valid acknowledgement)
  ... | Observation.found row valid (Observation.corrected identity changed) =
    settled w (superseded row valid identity changed)

  -- An empty model reply can arrive before it submits anything, or after
  -- another caller has saved a review. Read the selected experience first.
  -- Once the missing submission has been explained, the same empty reply
  -- with no saved review requires repair outside this attempt.
  submissionDetail : Work → Text
  submissionDetail w with Work.lastRejection w
  ... | nothing with Work.lastCompletionClaim w
  ...   | nothing = toList "There is no saved review for the selected experience revision."
  ...   | just claim = toList "There is no saved review for the selected experience revision. The agent's completion claim was: " ++ claim
  submissionDetail w | just rejected = toList "The last submission was rejected. " ++ Rejection.detail rejected

  noPriorRejection : Maybe Rejection → Bool
  noPriorRejection nothing = true
  noPriorRejection (just _) = false

```

## When may Mimir edit a rejected review?

A second completion claim cannot supply missing evidence. Only the actual
arguments of a refused review and its structured undeclared-candidate
fault can authorize a correction. A pattern describes a procedure. An
assessment of that pattern as a belief is invalid. If the fault points
to such an assessment, remove all such assessments in the same draft.
If an extracted item loses its last assessment, mark its complete source
unresolved. Otherwise the review would falsely claim complete coverage.

For example, a valid assessment of a different belief survives, even if
it shares the source. An unrelated error or an out-of-range index leaves
no automatic edit. Asking the backend to invent a replacement would lose
this distinction. The new arguments return through normal submission
and readback, with no direct publication permission.

```agda
  open import Data.Bool using (not; _∨_)
  open import Data.List using (filterᵇ)
  open Scoped using (get; put)

  itemsOf : String → V.Value → List V.Value
  itemsOf key value with get key value
  ... | V.array rows = rows
  ... | _ = []

  sameString : V.Value → V.Value → Bool
  sameString (V.string x) (V.string y) = does (x ≟Text y)
  sameString _ _ = false

  usesPattern : V.Value → V.Value → Bool
  usesPattern review a = any (λ c →
    sameString (get "kind" c) (V.string (toList "pattern")) ∧
    sameString (get "key" c) (get "candidate_key" (get "target" a))) (itemsOf "candidates" review)

  refers : V.Value → V.Value → Bool
  refers item a = any (sameString (get "id" item)) (itemsOf "item_ids" a) ∨
    any (sameString (get "key" item)) (itemsOf "item_keys" a)

  repairSource : V.Value → List V.Value → List V.Value → V.Value → V.Value
  repairSource review removed kept row with
    sameString (get "status" row) (V.string (toList "complete")) ∧
    any (λ item → sameString (get "source_ref" item) (get "source_ref" row) ∧
      any (refers item) removed ∧ not (any (refers item) kept)) (itemsOf "extracted_items" review)
    | get "reason" row
  ... | true | V.string reason = put "status" (V.string (toList "unresolved"))
    (put "reason" (V.string (reason ++ toList
      " An assessment with an invalid target was removed. Extracted statements still need assessment.")) row)
  ... | _ | _ = row

  pointsToPattern : V.Value → ℕ → List V.Value → Bool
  pointsToPattern review _ [] = false
  pointsToPattern review zero (a ∷ _) = usesPattern review a
  pointsToPattern review (suc i) (_ ∷ as) = pointsToPattern review i as

  corrected : V.Value → V.Value → ℕ → Maybe V.Value
  corrected args review i with Scope.W.reviewInput review | pointsToPattern review i (itemsOf "assessments" review)
  ... | inj₂ _ | true = just (put "review" revised args)
    where
    rows = itemsOf "assessments" review
    kept = filterᵇ (λ a → not (usesPattern review a)) rows
    removed = filterᵇ (usesPattern review) rows
    revised = put "assessments" (V.array kept) (put "source_coverage"
      (V.array (map (repairSource review removed kept) (itemsOf "source_coverage" review))) review)
  ... | _ | _ = nothing

  repair : V.Value → Validation.Fault → Maybe V.Value
  repair args (Validation.problem (Validation.fieldKey r ∷ Validation.fieldKey a ∷ Validation.index i ∷
    Validation.fieldKey t ∷ Validation.fieldKey k ∷ []) Validation.missingReference _) with
    does (r ≟Text toList "review") ∧ does (a ≟Text toList "assessments") ∧
    does (t ≟Text toList "target") ∧ does (k ≟Text toList "candidate_key")
  ... | true = corrected args (get "review" args) i
  ... | false = nothing
  repair _ _ = nothing

  correction : Maybe Rejection → Maybe V.Value
  correction nothing = nothing
  correction (just r) with Rejection.attempted r
  ... | nothing = nothing
  ... | just (args , fault) = repair args fault

  correctionHasSource : ∀ rejected draft → correction rejected ≡ just draft →
    Σ Rejection (λ r → (rejected ≡ just r) ×
      Σ V.Value (λ args → Σ Validation.Fault (λ fault →
        (Rejection.attempted r ≡ just (args , fault)) × (repair args fault ≡ just draft))))
  correctionHasSource nothing draft ()
  correctionHasSource (just r) draft proof with Rejection.attempted r in attempted
  ... | just (args , fault) = r , refl , args , fault , attempted , proof
  ... | nothing = Data.Empty.⊥-elim (impossible proof)
    where
    impossible : ∀ {A : Set} {a : A} → nothing ≡ just a → Data.Empty.⊥
    impossible ()

  missingSubmission : Work → Script State
  missingSubmission w with Work.submissionRequested w
  ... | false = done (loop (record w
    { submissionRequested = true
    ; concluding = noPriorRejection (Work.lastRejection w)
    ; last = just (feedback "review_not_saved"
        (submissionDetail w)
        "Finish the review now using the source, evidence, and tool results already available. Return a review message for the selected experience. Mimir supplies the revisions and saves it. Correct any rejected fields. Omit unsupported belief candidates. Ask a specific question only if a human decision or unavailable fact is required.") }))
  ... | true with correction (Work.lastRejection w)
  ...   | just draft = done (correcting (record w { lastRejection = nothing }) draft)
  ...   | nothing = firstDiagnostic w (toList "review_experience")
      (submissionDetail w) nothing >>= λ recorded →
      interrupted recorded (Policy.noSubmission (submissionDetail w)) "review_requires_repair"
        (error (submissionDetail w) nothing)

  afterDone : Work → Reply observe → Script State
  afterDone w (inj₁ failure) = readbackUnavailable w failure
  afterDone w (inj₂ snapshot) with Observation.observe pin snapshot
  ... | Observation.unavailable =
    readbackUnavailable w (error (toList "The selected experience is unavailable for review confirmation.") nothing)
  ... | Observation.malformed failure =
    readbackUnavailable w (error (Display.fault display failure) nothing)
  ... | Observation.found _ _ (Observation.pending _ _ _) = missingSubmission w
  ... | Observation.found row valid (Observation.confirmed acknowledgement) =
    settled w (reviewed row valid acknowledgement)
  ... | Observation.found row valid (Observation.corrected identity changed) =
    settled w (superseded row valid identity changed)

  pendingDoneContinuesWithSubmissionRequest :
    ∀ w snapshot stored valid identityMatches sameRevision unconfirmed →
    Observation.observe pin snapshot ≡
      Observation.found stored valid (Observation.pending identityMatches sameRevision unconfirmed) →
    Work.submissionRequested w ≡ false →
    Σ Work (λ next → afterDone w (inj₂ snapshot) ≡ done (loop next) ×
      Work.submissionRequested next ≡ true)
  pendingDoneContinuesWithSubmissionRequest w snapshot stored valid match same unconfirmed observed requested
    rewrite observed | requested = _ , refl , refl


  infrastructure : Work → Text → Error → Script State
  infrastructure w name failure = closeAttempt (
    firstDiagnostic w name (Error.detail failure) (Error.source failure) >>= λ recorded →
    afterCleanup recorded (Policy.toolStopped (Error.detail failure)) "tool_error" failure)

  alreadyExplained : Work → Text → CorrectionKey → Bool
  alreadyExplained w name detail = any (λ { (previousName , previousDetail) →
    does (name ≟Text previousName) ∧ sameKey detail previousDetail }) (Work.sentCorrections w)

  retryDraft : Maybe (V.Value × Validation.Fault) → Maybe V.Value
  retryDraft nothing = nothing
  retryDraft (just (args , fault)) = repair args fault

  remember : CorrectionKey → Maybe (V.Value × Validation.Fault) → Work → Text → Error → V.Value → Script State
  remember key attempted w name problem guidance with alreadyExplained w name key
  ... | true with retryDraft attempted
  ...   | just draft = done (correcting (record w { lastRejection = nothing }) draft)
  ...   | nothing = interrupted w (Policy.noSubmission (Error.detail problem)) "tool_rejected" problem
  remember key attempted w name problem guidance | false = done (loop (record w
      { sentCorrections = (name , key) ∷ Work.sentCorrections w
      ; last = just guidance
      ; lastRejection = just (rejection name (Error.detail problem) (Error.source problem) attempted)
      ; submissionRequested = false ; pendingMessages = [] }))

```

A change in display wording cannot create another opportunity. Compare
the tool, path, code and explanation of structured failures. Different
indices can require different corrections even when the message is
identical. A repeated eligible fault uses the same draft repair as a
missing submission. Otherwise the attempt stops.

A correction consumes a scarce opportunity. Giving each adapter its own allowance
would make the number of attempts depend on how many layers noticed the fault. The
work record carries the state through feedback. `exhaustionEndsAttempt` states what
happens when the evaluator fails again, even if the new explanation differs.

```agda
  correct : Work → Text → Error → V.Value → Script State
  correct w name problem = remember (plain (Error.detail problem)) nothing w name problem

  eligibleDraft : Text → Scoped.Failure → Maybe (V.Value × Validation.Fault)
  eligibleDraft name (Scoped.undeclared args fault) with conclusionTool name
  ... | true = just (args , fault)
  ... | false = nothing
  eligibleDraft _ _ = nothing

  correctProtocol : Work → Error → V.Value → Script State
  correctProtocol w problem guidance with Work.correctingReply w
  ... | true = interrupted w (Policy.invalidReply (Error.detail problem)) "invalid_judge_reply" problem
  ... | false = done (loop (record w { correctingReply = true ; last = just guidance ; pendingMessages = [] }))

  exhaustionEndsAttempt : ∀ w problem guidance → Work.correctingReply w ≡ true →
    correctProtocol w problem guidance ≡
      interrupted w (Policy.invalidReply (Error.detail problem)) "invalid_judge_reply" problem
  exhaustionEndsAttempt w problem guidance exhausted rewrite exhausted = refl

  correctionKey : Scoped.Failure → CorrectionKey
  correctionKey (Scoped.undeclared args fault) = structured fault
  correctionKey (Scoped.invalidReviewSchema fault) = structured fault
  correctionKey (Scoped.malformedReview value fault) = structured fault
  correctionKey failure = plain (Error.detail (scopedError failure))

  inputRejected : Work → Text → Scoped.Failure → Text → Script State
  inputRejected w name failure message = remember (correctionKey failure) (eligibleDraft name failure) w name (scopedError failure)
    (feedback "invalid_tool_arguments" message
      "Correct the indicated arguments and resubmit. If the intended value is unclear, ask the user.")

  data Continues : State → Set where
    continue : ∀ work → Continues (loop work)
    resubmit : ∀ work draft → Continues (correcting work draft)
    restartFromSource : ∀ report detail → Continues (finished (outcome report (inj₂ (Policy.noSubmission detail))))

  correctionContinues : ∀ w name failure message events result →
    Runs (inputRejected w name failure message) events result → Continues result
  correctionContinues w name failure message events result execution
    with alreadyExplained w name (correctionKey failure)
  ... | false with execution
  ...   | returned _ = continue _
  correctionContinues w name failure message events result execution | true
    with retryDraft (eligibleDraft name failure)
  ... | just draft with execution
  ...   | returned _ = resubmit _ _
  correctionContinues w name failure message events result execution | true | nothing with execution
  ... | replied _ _ tt (replied _ _ tt (returned _)) = restartFromSource _ _

  ordinaryFailure : Work → Text → Scoped.Failure → Script State
  ordinaryFailure w name (Scoped.needsUserDecision detail) =
    firstDiagnostic w name detail nothing >>= λ recorded →
      interrupted recorded (Policy.userDecision detail) "needs_input" (error detail nothing)
  ordinaryFailure w name failure with rejectionMessage failure
  ... | just message = inputRejected w name failure message
  ... | nothing = infrastructure w name (scopedError failure)

  conflict : Work → Text → Text → Script State
  conflict w name detail = correct w name (error detail nothing) candidateFeedback

```

A transport failure and a scoped refusal may look identical in the dialogue. Only
the latter can give the evaluator a way to change the input. Compare
`transportFailureStopsFirst` with `graphScopeRefusalContinues`. A second distinction
arises on submission. `correctedResponseRequiresReadback` keeps a plausible response
from serving as the final database receipt.

```agda
  afterTool : Work → Text → Scoped.Failure ⊎ V.Value → Script State
  afterTool w name (inj₁ (Scoped.candidateConflict detail)) with does (name ≟Text toList "review_experience")
  ... | true = conflict w name detail
  ... | false = ordinaryFailure w name (Scoped.candidateConflict detail)
  afterTool w name (inj₁ failure) = ordinaryFailure w name failure
  afterTool w name (inj₂ value) = next
    where
    updated = record w { last = just value }
    next : Script State
    next with does (name ≟Text toList "review_experience")
    ... | true = ask observe (afterObservation updated)
    ... | false = done (loop updated)

  transportFailureStopsFirst : ∀ w name detail →
    Σ (⊤ → Script State) (λ continuation →
      afterTool w name (inj₁ (Scoped.transport detail)) ≡ ask stopTool continuation)
  transportFailureStopsFirst w name detail = _ , refl

  graphScopeRefusalContinues : ∀ w name kind args belief events result →
    Scoped.textIs Scope.project (Scoped.get "project" belief) ≡ false →
    Runs (fromScoped (Scope.exactGraph kind args belief) >>= afterTool w name) events result →
    Continues result
  graphScopeRefusalContinues w name kind args belief events result outside execution
    rewrite Scope.graphScopeRefusal kind args belief outside =
    correctionContinues w name (Scoped.rejected Scope.graphScopeMessage)
      Scope.graphScopeMessage events result execution

  attempt : Work → Text → V.Value → Script State
  attempt w name arguments = fromScoped (Scope.run name arguments) >>= afterTool w name

  -- Host-produced corrections enter the same validation and feedback path.
  -- Their receipts cannot directly settle a revision or open a repair case.
  correctedSubmission : Work → V.Value → Script State
  correctedSubmission w arguments = attempt w (toList "review_experience") arguments

  correctedRejectionContinues : ∀ w failure message events result →
    Runs (inputRejected w (toList "review_experience") failure message) events result →
    Continues result
  correctedRejectionContinues w = correctionContinues w (toList "review_experience")

  newRejectionReplacesExplanation : ∀ w name problem guidance →
    alreadyExplained w name (plain (Error.detail problem)) ≡ false →
    Σ Work (λ updated →
      correct w name problem guidance ≡ done (loop updated) ×
      Work.lastRejection updated ≡
        just (rejection name (Error.detail problem) (Error.source problem) nothing) ×
      Work.submissionRequested updated ≡ false)
  newRejectionReplacesExplanation w name problem guidance fresh rewrite fresh =
    _ , refl , refl , refl

  correctedResponseRequiresReadback : ∀ w value →
    afterTool w (toList "review_experience") (inj₂ value) ≡
      ask observe (afterObservation (record w { last = just value }))
  correctedResponseRequiresReadback w value = refl

  malformedAttempt : Work → Text → Source.Failure → Script State
  malformedAttempt w name source = correct w name (error (Source.display source) (just source))
    (feedback "invalid_tool_arguments" (Source.Failure.detail source)
      "Correct the tool arguments using the supplied schema and resend the call.")

  answerFeedback : ∀ {recipient question context} → Information pin recipient question context → V.Value
  answerFeedback {recipient} {question} {context} answer = Encoding.object
    (("kind" , V.string (toList "answer")) ∷
     ("recipient" , V.string (Interaction.audienceName recipient)) ∷
     ("question" , V.string question) ∷ ("context" , V.string context) ∷
     ("answer" , V.string (Information.answer answer)) ∷
     ("evidence" , V.string (Information.evidence answer)) ∷ [])

  afterInformation : ∀ {recipient question context} → Work →
    Error ⊎ Maybe (Information pin recipient question context) → Script State
  afterInformation w (inj₁ failure) = infrastructure w (toList "agent dialogue") failure
  afterInformation {recipient} {question} {context} w (inj₂ nothing) =
    interrupted w (Policy.questionPending recipient question context) "needs_answer" (error question nothing)
  afterInformation w (inj₂ (just answer)) = done (loop (record w { last = just (answerFeedback answer) }))

  afterExplanation : Work → Error ⊎ ⊤ → Script State
  afterExplanation w (inj₁ failure) = infrastructure w (toList "agent explanation") failure
  afterExplanation w (inj₂ _) = done (loop (record w
    { last = just (feedback "explanation_received" (toList "The explanation was delivered.")
        "Continue the investigation, ask for information, or submit the review.") }))

  unexpectedConclusionTool : Work → Text → Script State
  unexpectedConclusionTool w name = interrupted w (Policy.noSubmission detail)
    "review_requires_repair" (error detail nothing)
    where
    detail = toList "The judge requested another tool after claiming completion: " ++ name

  parsedToolMessage : Work → Text → V.Value → Script State
  parsedToolMessage w name value with Work.concluding w | conclusionTool name
  ... | true | false = unexpectedConclusionTool w name
  ... | _ | _ = attempt (record w { concluding = false }) name value

  conclusionRefusesOtherTools : ∀ w name value → Work.concluding w ≡ true →
    conclusionTool name ≡ false → parsedToolMessage w name value ≡ unexpectedConclusionTool w name
  conclusionRefusesOtherTools w name value active other rewrite active | other = refl

  toolMessage : Work → Text → Text → Script State
  toolMessage w name args with Conversion.Contract.jsonValue conversion
    (Conversion.Contract.encodeUTF8 conversion args)
  ... | Conversion.parsed value = parsedToolMessage w name value
  ... | Conversion.rejected failure = malformedAttempt w name
    (Source.Current.json conversion (toList "invalid agent tool arguments")
      (Conversion.Contract.encodeUTF8 conversion args) failure)
  ... | Conversion.panicked detail = malformedAttempt w name
    (Source.Current.input conversion (toList "invalid agent tool arguments")
      (Conversion.Contract.encodeUTF8 conversion args) detail)

  invalidTurn : Work → Text → Script State
  invalidTurn w reason = correctProtocol w (error reason nothing)
    (feedback "invalid_judge_reply" reason
      "Return a review with rationale and changes_json, evidence reads, or a specific user question. Mimir saves the decision.")

```

Treat a request to have Mimir write the review as feedback for its author. Routing
it through the human-question path would preserve the mistake as operator work.
`hostHandoffUsesOnlyFeedback` identifies the permitted continuation. The following
assembly and decoding functions explain which pieces Mimir supplies itself and which
pieces must actually arrive in the finding.

```agda
  hostHandoff : Work → Text → Text → Script State
  hostHandoff w reason action = invalidTurn w
    (toList "recipient must be user. Return the finding instead of asking Mimir to act.")

  hostHandoffUsesOnlyFeedback : ∀ w reason action →
    Work.correctingReply w ≡ false →
    Σ Work (λ next → hostHandoff w reason action ≡ done (loop next) ×
      Work.report next ≡ Work.report w × Work.correctingReply next ≡ true)
  hostHandoffUsesOnlyFeedback w reason action fresh rewrite fresh = _ , refl , refl , refl

  -- Assembly adds protected fields without replacing caller-supplied keys.
  -- The ordinary decoder rejects duplicates and any unrecognized fields.
  assemble : Text → V.Value → V.Value
  assemble why (V.object fields) = Encoding.object
    (("expected_review_revision" , V.signed (Observation.Pin.reviewRevision pin)) ∷
     ("review" , V.object
       ((toList "experience_id" , V.string Scope.canonicalID) ∷
        (toList "experience_revision" , V.signed (Observation.Pin.sourceRevision pin)) ∷
        (toList "reviewer" , V.string (toList "mimir-judge")) ∷
        (toList "rationale" , V.string why) ∷ fields)) ∷ [])
  assemble _ _ = V.null

  checkedArguments : Catalog.Tool → V.Value → Text ⊎ V.Value
  checkedArguments tool args with Scope.D.readTool tool args
  ... | inj₁ failure = inj₁ (Display.fault display failure)
  ... | inj₂ _ = inj₂ args

  parseObject : Text → Text ⊎ V.Value
  parseObject raw with Conversion.Contract.jsonValue conversion (Conversion.Contract.encodeUTF8 conversion raw)
  ... | Conversion.parsed obj@(V.object _) = inj₂ obj
  ... | _ = inj₁ (toList "Expected one JSON object encoded as text.")

  finding : Text → Text → Text ⊎ V.Value
  finding why changes with nonblank why
  ... | false = inj₁ (toList "rationale must explain the evidence.")
  ... | true with parseObject changes
  ...   | inj₁ reason = inj₁ (toList "changes_json: " ++ reason)
  ...   | inj₂ obj = checkedArguments Catalog.reviewExperience (assemble why obj)

  readRequest : Text → Text → Text ⊎ V.Value
  readRequest name args with Tools.decode name
  ... | inj₁ faultDetail = inj₁ (Display.fault display faultDetail)
  ... | inj₂ Tools.review = inj₁ (toList "Mimir saves the review. Return a finding.")
  ... | inj₂ (Tools.query q) with parseObject args
  ...   | inj₁ reason = inj₁ (toList "arguments_json: " ++ reason)
  ...   | inj₂ obj = checkedArguments (Tools.queryOperation q) obj

  -- The queue is filled only after every element passes admission.
  checkReads : List Interaction.Message → Maybe Text
  checkReads [] = nothing
  checkReads (Interaction.call name args ∷ rest) with readRequest name args
  ... | inj₁ reason = just reason
  ... | inj₂ _ = checkReads rest
  checkReads (_ ∷ _) = just (toList "Send evidence reads separately.")

  human : Interaction.NeedKind → Text → Text → Maybe Text
  human need request context with Questions.accept need request context
  ... | true = nothing
  ... | false = just (toList "Ask one direct question about the missing fact or decision and supply context.")

  checkTurn : List Interaction.Message → Maybe Text
  checkTurn (Interaction.ask Interaction.user need q c ∷ []) = human need q c
  checkTurn batch@(Interaction.call _ _ ∷ _) = checkReads batch
  checkTurn (Interaction.review why changes ∷ rest) with finding why changes
  ... | inj₁ reason = just reason
  ... | inj₂ _ with rest
  ...   | [] = nothing
  ...   | Interaction.ask Interaction.user need q c ∷ [] = human need q c
  ...   | _ = just (toList "Only one user question may follow a review.")
  checkTurn _ = just (toList "Expected a finding, a user decision or evidence reads. Host delegation is invalid.")

  -- Every expressible message is assembled here. Adding a message without a
  -- continuation makes this definition incomplete under --safe.
  afterMessage : Work → Interaction.Message → Script State
  afterMessage w (Interaction.review why changes) with finding why changes
  ... | inj₁ reason = invalidTurn w reason
  ... | inj₂ args = attempt w (toList "review_experience") args
  afterMessage w (Interaction.call name args) with readRequest name args
  ... | inj₁ reason = invalidTurn w reason
  ... | inj₂ obj = parsedToolMessage w name obj
  afterMessage w (Interaction.ask Interaction.host _ question context) =
    hostHandoff w context question
  afterMessage w (Interaction.ask Interaction.user _ question context) =
    ask (answerQuestion Interaction.user question context) (afterInformation w)
  afterMessage w (Interaction.explain reasoning) =
    ask (deliverExplanation reasoning) (afterExplanation w)
  afterMessage w (Interaction.blocked Interaction.host reason remedy) =
    hostHandoff w reason remedy
  afterMessage w (Interaction.blocked Interaction.user _ _) =
    invalidTurn w (toList "Obstacles are historical messages only.")

  afterMessage w (Interaction.claim explanation) =
    ask observe (afterDone (record w { lastCompletionClaim = just explanation }))

  informationPreservesTask : ∀ {recipient question context} w
    (answer : Information pin recipient question context) →
    Σ Work (λ continued →
      afterInformation w (inj₂ (just answer)) ≡ done (loop continued) ×
      Work.report continued ≡ Work.report w ×
      Work.pendingMessages continued ≡ Work.pendingMessages w)
  informationPreservesTask w answer = _ , refl , refl , refl

  unansweredQuestionCleansUp : ∀ w recipient question context →
    afterInformation {recipient} {question} {context} w (inj₂ nothing) ≡
    interrupted w (Policy.questionPending recipient question context) "needs_answer" (error question nothing)
  unansweredQuestionCleansUp w recipient question context = refl

  completionClaimRequiresReadback : ∀ w explanation →
    afterMessage w (Interaction.claim explanation) ≡
      ask observe (afterDone (record w { lastCompletionClaim = just explanation }))
  completionClaimRequiresReadback w explanation = refl

  scopeFailure : Work → Scoped.Failure → Script State
  scopeFailure w failure with rejectionMessage failure
  ... | just reason = invalidTurn w reason
  ... | nothing = infrastructure w (toList "scope validation") (scopedError failure)

  preflight : Work → List Interaction.Message → Script State → Script State
  preflight w [] accepted = accepted
  preflight w (Interaction.call name args ∷ rest) accepted with Tools.decode name | readRequest name args
  ... | inj₂ (Tools.query q) | inj₂ obj =
    fromScoped (Scope.before (Tools.query q) obj) >>= λ where
      (inj₁ failure) → scopeFailure w failure
      (inj₂ _) → preflight w rest accepted
  ... | _ | _ = invalidTurn w (toList "Expected an allowed evidence read.")
  preflight w (Interaction.review why changes ∷ rest) accepted with finding why changes
  ... | inj₁ reason = invalidTurn w reason
  ... | inj₂ args = fromScoped (Scope.before Tools.review args) >>= λ where
    (inj₁ failure) → scopeFailure w failure
    (inj₂ _) → preflight w rest accepted
  preflight w (Interaction.ask Interaction.user need question context ∷ rest) accepted
    with Questions.accept need question context
  ... | true = preflight w rest accepted
  ... | false = invalidTurn w (toList "Expected a missing fact or decision.")
  preflight w (_ ∷ _) _ = invalidTurn w (toList "A finding or a specific human decision is required.")

  validatedTurn : Work → List Interaction.Message → Script State
  validatedTurn w messages with checkTurn messages
  ... | just reason = invalidTurn w reason
  ... | nothing = preflight w messages (done (loop (record w
    { pendingMessages = messages ; correctingReply = false })))

  badShapeCannotDispatch : ∀ w messages reason →
    checkTurn messages ≡ just reason →
    validatedTurn w messages ≡ invalidTurn w reason
  badShapeCannotDispatch w messages reason bad rewrite bad = refl

  afterModel : Work → Answer → Script State
  afterModel w (response raw received checked) = validatedTurn w (Interaction.contents received)
  afterModel w (invalidResponse raw failure checked) = invalidTurn w (Display.fault display failure)
  afterModel w (backendError failure) =
    interrupted w (Policy.modelStopped (Error.detail failure) nothing) "backend_error" failure
  afterModel w (backendUnavailable failure) =
    interrupted w (Policy.backendUnavailable (Error.detail failure)) "backend_configuration" failure
  afterModel w (providerWaiting failure signal) =
    interrupted w (Policy.modelStopped (Error.detail failure) (just signal)) "provider_unavailable" failure

  data Step : Set where
    internal : State → Step
    external : (effect : Effect) → (Reply effect → State) → Step
    stopped : Outcome → Step

  next : State → Step
  next (loop w) with Work.pendingMessages w
  ... | [] = external (nextModel interactionPrompt (Work.last w)) (λ reply → executing (afterModel w reply))
  ... | message ∷ remaining = internal
    (executing (afterMessage (record w { pendingMessages = remaining }) message))
  next (correcting w arguments) = internal (executing (correctedSubmission w arguments))
  next (executing (done state)) = internal state
  next (executing (ask effect continuation)) = external effect (λ reply → executing (continuation reply))
  next (finished result) = stopped result

```

An isolated handler can say what to do next, but a conversation needs evidence that
the next step starts where the previous one ended. `Transition` distinguishes
internal movement from a step across the service boundary. `Trace` chains those
steps. A finite trace describes an admitted execution and does not guarantee that a
provider eventually answers.

```agda
  data Transition : State → Maybe P.Event → State → Set where
    internalStep : ∀ {before after} → next before ≡ internal after → Transition before nothing after
    externalStep : ∀ {before effect continuation} → next before ≡ external effect continuation →
      (reply : Reply effect) → Transition before (just (effect , reply)) (continuation reply)

  data Trace : State → List (Maybe P.Event) → State → Set where
    empty : ∀ {state} → Trace state [] state
    step : ∀ {before middle after event events} → Transition before event middle →
      Trace middle events after → Trace before (event ∷ events) after

  start : R.Report → State
  start report = loop (work report [] nothing nothing false false nothing [] false)
```
