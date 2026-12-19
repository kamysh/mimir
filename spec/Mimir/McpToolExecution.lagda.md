# Which checks justify a successful reply?

Supply the result of the actual guarded operation. Returning a plausible success
before execution could report a review that never reached storage.

A valid tool name accompanies malformed arguments. Return
correction guidance before attempting the operation.

Executing first risks a side effect from a rejected request.

Distinguish misspelling a tool from passing malformed arguments to a known tool. The
first case should point the caller back to discovery. The second should explain the
offending fields. `Diagnostic` preserves the distinction before execution. `Success`
then ties a projected value to the named, decoded operation through `successWitness`
and `successHasSource`. The service round also binds the original request
identity and arguments. Reusing a successful answer from another round
would leave the request state or the committed transition unmatched.

```agda
{-# OPTIONS --safe #-}
-- A successful tool reply comes from a guarded application operation.
module Mimir.McpToolExecution where

open import Data.List using (List; []; _∷_)
import Data.List.Properties as List
open import Data.Nat using (ℕ; _≟_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Mimir.Validation using (Fault)
import Mimir.Validation as Validation
open import Mimir.SourceReview using (_≟Text_)
import Mimir.StructuredValue as V
open import Mimir.Text using (Text)
import Mimir.ToolCatalog as T
import Mimir.McpEnvelope as Envelope
import Mimir.PublicRequest as Request
import Mimir.ApplicationProtocol as Application
import Mimir.ServiceExecution as ServiceRun
import Mimir.ApplicationStore as Store
import Mimir.GraphMutationProtocol as Mutation
import Mimir.GraphReadProtocol as GraphRead
import Mimir.BeliefEmbedding as BeliefEmbedding
import Mimir.DocumentQuery as DocumentQuery
import Mimir.Reembedding as Reembedding
import Mimir.InferenceProtocol as Inference
open import Mimir.UUIDGroups using (UUID)
import Mimir.ApplicationOutput as Output
import Mimir.PublicEncoding as Encoding
import Mimir.StandardLibrary as Conversion
import Mimir.LearningOperations as Learning
import Mimir.ReviewRecord as Review
import Mimir.ExperienceRecord as Experience
import Mimir.LearningQueryProtocol as Query

all : List T.Tool
all = T.insertBelief ∷ T.deleteBelief ∷ T.deleteProject ∷ T.deletePattern ∷ T.insertPattern ∷
  T.recordSupport ∷ T.recordCause ∷ T.recordDefeat ∷ T.recordContradiction ∷
  T.getBelief ∷ T.listBeliefs ∷ T.listPatterns ∷ T.getContradictions ∷
  T.decayAll ∷ T.sweepExpiredDefeated ∷ T.queryRelevant ∷ T.addEvidence ∷ T.getEvidence ∷
  T.propagateFrom ∷ T.queryIntervention ∷ T.loadDocument ∷ T.queryDocument ∷ T.clearDocument ∷
  T.getLearningReview ∷ T.learningCapabilities ∷ T.getLessonAssessment ∷ T.lessonAssessmentHistory ∷
  T.explainBelief ∷ T.recordExperience ∷ T.pendingExperiences ∷ T.reviewExperience ∷
  T.getExperience ∷ T.experienceHistory ∷ T.queryLearningContext ∷ []

find : Envelope.Text → List T.Tool → Maybe T.Tool
find name [] = nothing
find name (tool ∷ rest) with name ≟Text Envelope.literal (T.wireName tool)
... | yes _ = just tool
... | no _ = find name rest

lookup : Envelope.Text → Maybe T.Tool
lookup name = find name all

module Run (environment : Application.Environment) (format : Encoding.Formatting)
  (conversion : Conversion.Contract) where
  module A = Application.Run environment
  module P = Output.Project environment format using (project; success; failure)
  module D = Request.Decode conversion

  data Diagnostic : Set where
    unknownTool : Envelope.Text → Diagnostic
    invalidArguments : Fault → Diagnostic
    operationFailed : A.Result → Diagnostic
    userDecisionRequired : Text → Text → Diagnostic

  Result = Diagnostic ⊎ V.Value

  -- Only proved input refusals are correctable. Storage/provider failures
  -- retain their recovery path and cannot acquire this classification.
  learningValidation : Learning.Failure → Maybe Fault
  learningValidation (Learning.recordFailure failure) = Experience.correctionFault failure
  learningValidation (Learning.reviewFailure Review.invalidExpected) = just Learning.reviewRevisionFault
  learningValidation (Learning.reviewFailure (Review.invalid fault)) = just fault
  learningValidation (Learning.allocationFailure fault) = just fault
  learningValidation _ = nothing

  finish : A.Result → Result
  finish (A.reembeddingResult (Reembedding.needsDecision reason guidance)) = inj₁ (userDecisionRequired reason guidance)
  finish (A.needsDecision reason guidance) = inj₁ (userDecisionRequired reason guidance)
  finish A.invalidRequestIdentity = inj₁ (invalidArguments
    (Validation.fault (Validation.key "id" ∷ []) Validation.wrongIdentity
      "Supply a string or integer request ID. No tool was executed."))
  finish (A.mutated (Mutation.embeddingFailed (BeliefEmbedding.needsInput reason guidance))) =
    inj₁ (userDecisionRequired reason guidance)
  finish (A.mutated Mutation.invalidPatternRate) = inj₁ (invalidArguments
    (Validation.fault (Validation.key "success_rate" ∷ []) Validation.invalidNumber
      "success_rate must be between 0 and 1"))
  finish (A.mutated Mutation.invalidEdgeWeight) = inj₁ (invalidArguments
    (Validation.fault (Validation.key "weight" ∷ []) Validation.invalidNumber
      "weight must be between 0 and 1"))
  finish A.invalidGrounding = inj₁ (invalidArguments
    (Validation.fault (Validation.key "weight" ∷ []) Validation.invalidNumber
      "weight must be between 0 and 1"))
  finish (A.mutated Mutation.invalidOrigin) = inj₁ (invalidArguments
    (Validation.fault (Validation.key "provenance" ∷ []) Validation.unsupportedCombination
      "Cite an independent user instruction or document. Use record_experience for claims derived from an incident."))
  finish (A.documentQueryResult DocumentQuery.invalidContext) = inj₁ (invalidArguments
    (Validation.fault (Validation.key "context" ∷ []) Validation.emptyText
      "Document search requires nonblank context. Supply the text or question to search for, then resubmit."))
  finish (A.learningQueryResult (Query.invalidTarget fault)) = inj₁ (invalidArguments fault)
  finish (A.readResult GraphRead.missingBelief) = inj₁ (invalidArguments
    (Validation.fault (Validation.key "id" ∷ []) Validation.missingReference
      "Belief not found. Look up the desired belief and use its stored UUID."))
  finish original@(A.learned q (A.Learn.invalidRequest failure)) with learningValidation failure
  ... | just fault = inj₁ (invalidArguments fault)
  ... | nothing = inj₁ (operationFailed original)
  finish original@(A.learned q (A.Learn.transacted (A.Learn.T.refused failure cleanup))) with learningValidation failure
  ... | just fault = inj₁ (invalidArguments fault)
  ... | nothing = inj₁ (operationFailed original)
  finish result with P.project result
  ... | P.success value = inj₂ value
  ... | P.failure cause = inj₁ (operationFailed cause)

  invalidReviewRevisionIsCorrectable : ∀ q →
    finish (A.learned q (A.Learn.invalidRequest (Learning.reviewFailure Review.invalidExpected))) ≡
    inj₁ (invalidArguments Learning.reviewRevisionFault)
  invalidReviewRevisionIsCorrectable q = refl

  invalidLearningInputRequestsCorrection : ∀ q failure fault → learningValidation failure ≡ just fault →
    finish (A.learned q (A.Learn.invalidRequest failure)) ≡ inj₁ (invalidArguments fault)
  invalidLearningInputRequestsCorrection q failure fault classified rewrite classified = refl

  rolledBackLearningInputRequestsCorrection : ∀ q failure (cleanup : A.Learn.T.Cleanup q) fault → learningValidation failure ≡ just fault →
    finish (A.learned q (A.Learn.transacted (A.Learn.T.refused {q = q} failure cleanup))) ≡ inj₁ (invalidArguments fault)
  rolledBackLearningInputRequestsCorrection q failure cleanup fault classified rewrite classified = refl

  data Handled (identityValue : Envelope.Identity) (name : Envelope.Text) (raw : V.Value)
    (before : Store.World) : List A.Event → Result → Store.World → Set where
    unknown : lookup name ≡ nothing → Handled identityValue name raw before [] (inj₁ (unknownTool name)) before
    invalid : ∀ tool fault → lookup name ≡ just tool → D.readTool tool raw ≡ inj₁ fault →
      Handled identityValue name raw before [] (inj₁ (invalidArguments fault)) before

    executed : ∀ tool request events result after → lookup name ≡ just tool → D.readTool tool raw ≡ inj₂ request →
      ServiceRun.Bound environment request (A.startRequest identityValue name raw request) before events after result →
      Handled identityValue name raw before events (finish result) after


  record Operation (identityValue : Envelope.Identity) (name : Envelope.Text) (raw : V.Value)
    (before : Store.World) (events : List A.Event) (value : V.Value) (after : Store.World) : Set where
    constructor operation
    field
      tool : T.Tool
      request : Request.Request
      result : A.Result
      named : lookup name ≡ just tool
      decoded : D.readTool tool raw ≡ inj₂ request
      execution : ServiceRun.Bound environment request (A.startRequest identityValue name raw request) before events after result
      projected : finish result ≡ inj₂ value

  data Success (identityValue : Envelope.Identity) (name : Envelope.Text) (raw : V.Value)
    (before : Store.World) : List A.Event → V.Value → Store.World → Set where
    executed : ∀ events value after → Operation identityValue name raw before events value after →
      Success identityValue name raw before events value after

  successWitness : ∀ identityValue name raw before events reply value after → Handled identityValue name raw before events reply after →
    reply ≡ inj₂ value → Success identityValue name raw before events value after
  successWitness identityValue name raw before events reply value after (executed tool request events₁ result .after named decoded ran) same =
    executed events value after (operation tool request result named decoded ran same)

  successHasSource : ∀ identityValue name raw before events value after → Handled identityValue name raw before events (inj₂ value) after →
    Success identityValue name raw before events value after
  successHasSource identityValue name raw before events value after proof =
    successWitness identityValue name raw before events (inj₂ value) value after proof refl

  serviceCall : ∀ {id name raw old events value new} →
    Success id name raw old events value new →
    Σ Request.Request λ request → Σ A.Result λ result →
      ServiceRun.Bound environment request (A.startRequest id name raw request) old events new result
  serviceCall (executed _ _ _ op) = Operation.request op , Operation.result op , Operation.execution op
```
