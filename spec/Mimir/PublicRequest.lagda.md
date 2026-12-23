# Which request does each public action express?

Decode the complete operation with its own field rules. A search limit and a
review revision can both be integers without being interchangeable.

A public evidence request names the chunk and the belief. Preserve
their roles when translating it.

Passing two unlabelled IDs in order makes accidental reversal
hard to detect.

## Optional counts

Omit a count to request the default. An explicit null is a supplied value
of the wrong type. For example, an absent search limit requests all matches,
whereas a null limit earns a correction. Treating them alike would hide
misspelled or lost values from the caller. The same rule applies to the
evidence count. Very large positive limits still describe a valid upper
bound. A storage engine with a smaller row domain may return all available
rows when that bound exceeds every representable result size.

Tool names alone do not specify valid requests. A mutation and a query can both
mention a project and still require different fields. The constructors of `Request`
carry the arguments appropriate to each operation. `duplicateField` identifies an
ambiguity before later conversion can discard one occurrence.

```agda
{-# OPTIONS --safe #-}
-- All 34 MCP tools decode to concrete application operations. Invalid or
-- unknown fields are reported to the caller for correction.
module Mimir.PublicRequest where

open import Data.Bool using (Bool; true; false)
open import Data.Float.Base using (Float; _*_)
open import Data.Integer using (ℤ; +_) renaming (_*_ to _*ℤ_)
import Data.Integer.Properties as Integer
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.String using (toList)
open import Relation.Nullary using (yes; no)
open import Mimir.Text using (Text; nonblank)
open import Mimir.SourceReview using (_≟Text_)
open import Mimir.UUIDGroups using (UUID)
open import Mimir.Validation using (Fault)
open import Mimir.RecordDecoding using (_>>=_; mapResult; readArray)
open import Mimir.PublicInput
import Mimir.StructuredValue as V
import Mimir.Binary64 as Binary
import Mimir.ApplicationFloat as Numeric
import Mimir.StandardLibrary as Conversion
import Mimir.ToolCatalog as Tools
import Mimir.GraphMutationProtocol as Mutation
import Mimir.GraphReadProtocol as Read
import Mimir.GraphDeletion as Delete
import Mimir.InferenceProtocol as Inference
import Mimir.LearningOperations as Learning
import Mimir.LearningInput as Input
import Mimir.StructuredLearning as S
import Mimir.LearningQueryProtocol as Query
import Mimir.LearningWire as Wire
import Mimir.LearningCandidates as C
import Mimir.ReviewSchema as R
import Mimir.AssessmentSelection as Assessment
import Mimir.IndependentProvenance as Origin
import Mimir.Validation as Validation
open import Mimir.Collections using (module Equality)

module FieldNames = Equality Text _≟Text_

duplicateField : List (Text × V.Value) → Maybe Text
duplicateField [] = nothing
duplicateField ((name , value) ∷ rest) with FieldNames.present? name (map proj₁ rest)
... | yes repeated = just name
... | no unique = duplicateField rest

data Request : Set where
  mutation : Mutation.Request → Request
  read : Read.Request → Request
  delete : Delete.Kind → UUID → Request
  deleteProject : Text → Request
  inference : Inference.Request → Request
  sweepConfigured : Maybe Text → Float → Request
  relevant : Text → Maybe ℕ → Maybe Text → Maybe C.Memory → Bool → Maybe ℕ → Request
  addEvidence : UUID → UUID → Float → Request -- belief, chunk, weight
  removeEvidence : UUID → UUID → Request -- existing core-library API; no new MCP tool
  evidence : UUID → Request
  loadDocument : Text → Maybe Text → Request
  queryDocument : Text → Maybe Text → Maybe ℕ → Request
  clearDocument : Text → Request
  learning : Learning.Request → Request
  learningQuery : Query.Request → Request
  learningContext : Text → Text → Maybe ℕ → Request
  capabilities : Request
  reembed : Request -- existing CLI command; no additional MCP tool

memory : V.Value → Fault ⊎ C.Memory
memory = enum (("fact" , C.fact) ∷ ("experiential" , C.experiential) ∷ ("working" , C.working) ∷ [])

-- The same public tool name selects both its accepted fields and decoder.
allowedFields : Tools.Tool → List Text
allowedFields Tools.insertBelief = map toList ("provenance" ∷ "content" ∷ "probability" ∷ "confidence" ∷ "memory_type" ∷ "project" ∷ "supporting_passage_id" ∷ [])
allowedFields Tools.deleteBelief = map toList ("id" ∷ [])
allowedFields Tools.deleteProject = map toList ("project" ∷ [])
allowedFields Tools.deletePattern = map toList ("id" ∷ [])
allowedFields Tools.insertPattern = map toList ("situation" ∷ "approach" ∷ "success_rate" ∷ "project" ∷ [])
allowedFields Tools.recordSupport = map toList ("from_id" ∷ "to_id" ∷ "weight" ∷ [])
allowedFields Tools.recordCause = map toList ("from_id" ∷ "to_id" ∷ "weight" ∷ [])
allowedFields Tools.recordDefeat = map toList ("from_id" ∷ "to_id" ∷ "weight" ∷ [])
allowedFields Tools.recordContradiction = map toList ("id_a" ∷ "id_b" ∷ "weight" ∷ [])
allowedFields Tools.getBelief = map toList ("id" ∷ [])
allowedFields Tools.listBeliefs = map toList ("project" ∷ "memory_type" ∷ "limit" ∷ "offset" ∷ [])
allowedFields Tools.listPatterns = map toList ("project" ∷ [])
allowedFields Tools.getContradictions = map toList ("project" ∷ [])
allowedFields Tools.decayAll = map toList ("project" ∷ "decay_factor" ∷ [])
allowedFields Tools.sweepExpiredDefeated = map toList ("project" ∷ "prob_threshold" ∷ [])
allowedFields Tools.queryRelevant = map toList ("context" ∷ "limit" ∷ "project" ∷ "prefer_type" ∷ "include_evidence" ∷ "evidence_per_belief" ∷ [])
allowedFields Tools.addEvidence = map toList ("belief_id" ∷ "chunk_id" ∷ "weight" ∷ [])
allowedFields Tools.getEvidence = map toList ("belief_id" ∷ [])
allowedFields Tools.propagateFrom = map toList ("id" ∷ [])
allowedFields Tools.queryIntervention = map toList ("id" ∷ "value" ∷ [])
allowedFields Tools.loadDocument = map toList ("path" ∷ "project" ∷ [])
allowedFields Tools.queryDocument = map toList ("context" ∷ "project" ∷ "limit" ∷ [])
allowedFields Tools.clearDocument = map toList ("path" ∷ [])
allowedFields Tools.getLearningReview = map toList ("id" ∷ [])
allowedFields Tools.learningCapabilities = []
allowedFields Tools.getLessonAssessment = map toList ("project" ∷ "belief_id" ∷ "scope" ∷ "rubric" ∷ [])
allowedFields Tools.lessonAssessmentHistory = map toList ("project" ∷ "belief_id" ∷ "scope" ∷ "rubric" ∷ "offset" ∷ "limit" ∷ [])
allowedFields Tools.explainBelief = map toList ("id" ∷ "offset" ∷ "limit" ∷ [])
allowedFields Tools.recordExperience = map toList ("experience" ∷ "expected_revision" ∷ [])
allowedFields Tools.pendingExperiences = map toList ("project" ∷ "limit" ∷ "exclude_ids" ∷ [])
allowedFields Tools.reviewExperience = map toList ("review" ∷ "expected_review_revision" ∷ [])
allowedFields Tools.getExperience = map toList ("id" ∷ [])
allowedFields Tools.experienceHistory = map toList ("id" ∷ [])
allowedFields Tools.queryLearningContext = map toList ("context" ∷ "project" ∷ "limit" ∷ [])

-- An omitted preference is absent; an invalid supplied value is correctable.
memoryField : Text → V.Object.View → Fault ⊎ Maybe C.Memory
memoryField name fields with fields name
... | nothing = inj₂ nothing
... | just raw = mapResult just (V.withField name (memory raw))

defaultMemory : Maybe C.Memory → C.Memory
defaultMemory nothing = C.fact
defaultMemory (just kind) = kind

module Decode (conversion : Conversion.Contract) where
  open Numbers conversion
  sizeMaximum = Binary.powerMinusOne 64 -- installed 64-bit target
  module L = Wire.Decode conversion sizeMaximum

  float : V.Value → Fault ⊎ Float
  float raw = number raw >>= λ n → fromNumber n
    where
    fromNumber : Binary.Number → Fault ⊎ Float
    fromNumber n with Numeric.number n
    ... | nothing = bad "nonfinite JSON number"
    ... | just value = inj₂ value

  project : V.Object.View → Fault ⊎ Maybe Text
  project = present "project" V.asString

  explicitProject : V.Value → Fault ⊎ Text
  explicitProject raw = V.asString raw >>= validate
    where
    validate : Text → Fault ⊎ Text
    validate name with nonblank name
    ... | true = inj₂ name
    ... | false = inj₁ (Validation.fault [] Validation.emptyText
      "Choose a nonblank project for the experiences to search and resubmit.")

  integer : V.Value → Fault ⊎ ℕ
  integer = unsigned sizeMaximum

  positive : V.Value → Fault ⊎ ℕ
  positive raw = integer raw >>= λ where
    zero → inj₁ (Validation.fault [] Validation.invalidNumber "limit must be greater than zero")
    (suc n) → inj₂ (suc n)

  assessmentQuery : V.Object.View → Fault ⊎ Assessment.Query
  assessmentQuery fields = required "project" V.asString fields >>= λ project →
    required "belief_id" uuid fields >>= λ id → required "scope" V.asString fields >>= λ scope →
    required "rubric" V.asString fields >>= λ rubric → inj₂ (Assessment.query project id scope rubric)

  listRequestWith : Maybe Text → V.Object.View → Maybe C.Memory → Fault ⊎ Request
  listRequestWith selectedProject fields memory with fields (toList "limit")
  ... | nothing with fields (toList "offset")
  ...   | nothing = inj₂ (read (Read.listBeliefs selectedProject memory))
  ...   | just _ = inj₁ (Validation.fault (Validation.fieldKey (toList "offset") ∷ []) Validation.malformedInput "offset requires limit")
  listRequestWith selectedProject fields memory | just raw = V.withField (toList "limit") (positive raw) >>= λ limit →
    defaulted "offset" 0 integer fields >>= λ offset →
    inj₂ (read (Read.beliefPage selectedProject memory limit offset))

  listRequest : V.Object.View → Maybe C.Memory → Fault ⊎ Request
  listRequest fields memory = project fields >>= λ selectedProject → listRequestWith selectedProject fields memory

  edgeRequest : R.Relation → V.Object.View → Fault ⊎ Request
  edgeRequest relation fields = required "from_id" uuid fields >>= λ from →
    required "to_id" uuid fields >>= λ to → required "weight" number fields >>= λ weight →
    inj₂ (mutation (Mutation.edge from to relation weight))

  validOrigin : V.Value → Fault ⊎ Origin.Provenance
  validOrigin raw = Wire.origin raw >>= check
    where
    check : Origin.Provenance → Fault ⊎ Origin.Provenance
    check origin with Origin.validate origin
    ... | Validation.rejected fault invalid = inj₁ fault
    ... | Validation.accepted valid = inj₂ origin

  decodeExperience : ℤ → V.Object.View → Fault ⊎ Request
  decodeExperience expected fields with expected Integer.≟ (+ 0)
  ... | yes _ = mapResult (λ draft → learning (Learning.createExperience draft))
    (required "experience" (L.experienceInput L.newExperienceIdentity) fields)
  ... | no _ = mapResult (λ accepted → learning (Learning.recordExperience accepted expected))
    (required "experience" (L.experienceInput (required "id" uuid)) fields)

```

## Which mistakes can the caller fix before storage?

Read the review as a record, then decode the expected revision. A missing
reviewer is a structural fault. A blank reviewer is a valid string, so a
missing revision wins in the latter case. A candidate marked `Working`
also has a recognized spelling. Advertising only persistent choices helps
a caller construct a valid review, but using that menu as a decoder would
hide a missing revision.

Once both fields decode, require room to advance the revision. Then apply
the review checks that need no stored identities, in the order used by
`ReviewSchema`. For example, a blank second candidate situation identifies
`review.candidates[1].situation`. A generic rejection of the parent would
leave the caller searching every candidate. Keep the exact explanations
in the fault and its displayed reason so clients receive the same advice.
Checks that depend on allocated items or stored evidence remain in the
transaction.

```agda
  finalDecision : Input.Review → Fault ⊎ Input.Review
  finalDecision r with Input.Review.choice r | Input.Review.citation r |
    Input.Review.candidates r | Input.Review.feedbacks r
  ... | S.reinforce | just _ | [] | [] = inj₂ r
  ... | S.accept | just _ | _ ∷ [] | [] = inj₂ r
  ... | S.support | just _ | [] | R.feedback _ R.support _ ∷ [] = inj₂ r
  ... | S.defeat | just _ | [] | R.feedback _ R.defeat _ ∷ [] = inj₂ r
  ... | S.unsupported | nothing | [] | [] = inj₂ r
  ... | S.redundant | nothing | [] | [] = inj₂ r
  ... | _ | _ | _ | _ = inj₁ (Validation.fault (Validation.key "decision" ∷ [])
    Validation.unsupportedCombination "Provide exactly the change required by the decision.")

  reviewContent : Input.Review → Fault ⊎ Input.Review
  reviewContent r = V.withField (toList "review") (
    Validation.result (Validation.at (Validation.key "experience_revision")
      (Validation.check (Validation.fault [] Validation.staleRevision "experience revision must be positive")
        ((+ 0) Integer.<? Input.Review.experienceRevision r))) >>= λ _ →
    Validation.result (Validation.at (Validation.key "reviewer") (C.checkNonblank (Input.Review.reviewer r))) >>= λ _ →
    Validation.result (Validation.at (Validation.key "rationale") (C.checkNonblank (Input.Review.rationale r))) >>= λ _ →
    Validation.result (Validation.at (Validation.key "candidates")
      (Validation.allChecked C.validate (Input.Review.candidates r))) >>= λ _ → finalDecision r)

  admitReview : Input.Review → ℤ → Fault ⊎ Request
  admitReview r expected with Learning.expectedValid expected
  ... | false = inj₁ Learning.reviewRevisionFault
  ... | true = reviewContent r >>= λ checked → inj₂ (learning (Learning.reviewExperience checked expected))

  decode : Tools.Tool → V.Object.View → Fault ⊎ Request
  decode Tools.insertBelief fields = required "provenance" validOrigin fields >>= λ origin →
    required "supporting_passage_id" uuid fields >>= λ passage →
    required "content" V.asString fields >>= λ content → required "probability" float fields >>= λ probability →
    required "confidence" float fields >>= λ confidence → memoryField (toList "memory_type") fields >>= λ kind →
    project fields >>= λ selectedProject →
    inj₂ (mutation (Mutation.belief content probability confidence selectedProject (defaultMemory kind) (just origin) passage))
  decode Tools.deleteBelief fields = mapResult (delete Delete.belief) (required "id" uuid fields)
  decode Tools.deletePattern fields = mapResult (delete Delete.patternNode) (required "id" uuid fields)
  decode Tools.deleteProject fields = mapResult deleteProject (required "project" V.asString fields)
  decode Tools.insertPattern fields = required "situation" V.asString fields >>= λ situation →
    required "approach" V.asString fields >>= λ approach → required "success_rate" float fields >>= λ success →
    present "project" V.asString fields >>= λ project → inj₂ (mutation (Mutation.patternNode situation approach success project))
  decode Tools.recordSupport fields = edgeRequest R.supports fields
  decode Tools.recordCause fields = edgeRequest R.causes fields
  decode Tools.recordDefeat fields = edgeRequest R.defeats fields
  decode Tools.recordContradiction fields = required "id_a" uuid fields >>= λ from →
    required "id_b" uuid fields >>= λ to → castNatural 1 >>= λ one →
    defaulted "weight" one number fields >>= λ weight →
    inj₂ (mutation (Mutation.edge from to R.contradicts weight))
  decode Tools.getBelief fields = mapResult (λ id → read (Read.getBelief id)) (required "id" uuid fields)
  decode Tools.listBeliefs fields = memoryField (toList "memory_type") fields >>= listRequest fields
  decode Tools.listPatterns fields = project fields >>= λ selectedProject → inj₂ (read (Read.listPatterns selectedProject))
  decode Tools.getContradictions fields = project fields >>= λ selectedProject → inj₂ (inference (Inference.contradictions selectedProject))
  decode Tools.decayAll fields = project fields >>= λ selectedProject →
    defaulted "decay_factor" 0.99 float fields >>= λ factor → inj₂ (inference (Inference.decay selectedProject factor))
  decode Tools.sweepExpiredDefeated fields = project fields >>= λ selectedProject →
    required "prob_threshold" float fields >>= λ threshold →
    inj₂ (sweepConfigured selectedProject threshold)
  decode Tools.queryRelevant fields = required "context" V.asString fields >>= λ context →
    memoryField (toList "prefer_type") fields >>= λ preference →
    project fields >>= λ selectedProject → present "limit" positive fields >>= λ limit →
    defaulted "include_evidence" false V.asBoolean fields >>= λ include →
    present "evidence_per_belief" positive fields >>= λ per →
    inj₂ (relevant context limit selectedProject preference include per)
  decode Tools.addEvidence fields = required "belief_id" uuid fields >>= λ belief →
    required "chunk_id" uuid fields >>= λ chunk →
    defaulted "weight" 1.0 float fields >>= λ weight → inj₂ (addEvidence belief chunk weight)
  decode Tools.getEvidence fields = mapResult evidence (required "belief_id" uuid fields)
  decode Tools.propagateFrom fields = mapResult (λ id → inference (Inference.propagate id)) (required "id" uuid fields)
  decode Tools.queryIntervention fields = required "id" uuid fields >>= λ id → required "value" float fields >>= λ value →
    inj₂ (inference (Inference.intervention id value))
  decode Tools.loadDocument fields = required "path" V.asString fields >>= λ path →
    project fields >>= λ selectedProject → inj₂ (loadDocument path selectedProject)
  decode Tools.queryDocument fields = required "context" V.asString fields >>= λ context →
    project fields >>= λ selectedProject → present "limit" positive fields >>= λ limit →
    inj₂ (queryDocument context selectedProject limit)
  decode Tools.clearDocument fields = mapResult clearDocument (required "path" V.asString fields)
  decode Tools.getLearningReview fields = mapResult (λ id → learningQuery (Query.currentReview id)) (required "id" uuid fields)
  decode Tools.learningCapabilities fields = inj₂ capabilities
  decode Tools.getLessonAssessment fields = mapResult (λ q → learningQuery (Query.score q)) (assessmentQuery fields)
  decode Tools.lessonAssessmentHistory fields = assessmentQuery fields >>= λ q →
    defaulted "offset" 0 integer fields >>= λ offset → present "limit" positive fields >>= λ limit →
    inj₂ (learningQuery (Query.assessmentHistory q offset limit))
  decode Tools.explainBelief fields = required "id" uuid fields >>= λ id →
    defaulted "offset" 0 integer fields >>= λ offset → present "limit" positive fields >>= λ limit →
    inj₂ (read (Read.explain id offset limit))
  decode Tools.recordExperience fields = required "expected_revision" i64 fields >>= λ expected →
    decodeExperience expected fields
  decode Tools.reviewExperience fields = required "review" L.reviewInput fields >>= λ review →
    required "expected_review_revision" i64 fields >>= admitReview review
  decode Tools.pendingExperiences fields = present "project" V.asString fields >>= λ project →
    present "limit" positive fields >>= λ limit → defaulted "exclude_ids" [] (readArray uuid) fields >>= λ excluded →
    inj₂ (learningQuery (Query.pending project limit excluded))
  decode Tools.getExperience fields = mapResult (λ id → learningQuery (Query.experience id)) (required "id" uuid fields)
  decode Tools.experienceHistory fields = mapResult (λ id → learningQuery (Query.history id)) (required "id" uuid fields)
  decode Tools.queryLearningContext fields = required "context" V.asString fields >>= λ context →
    required "project" explicitProject fields >>= λ project → present "limit" positive fields >>= λ limit →
    inj₂ (learningContext context project limit)

```

## Which correction comes first?

The ordered fields of the request are the fields in encounter order on
the wire. A repeated key makes the entire envelope invalid at the JSON
boundary. For an otherwise valid object, `checkKnown` selects the first
unknown name from that original list. Sorting a map would change the
answer for `z` followed by `a`. Once names are known, use the order of
`decode`, including each helper it calls. Missing and ill-typed fields
compete in that order. Checking all missing fields first would point at
`approach` when `situation` already has the wrong type. A blank belief
insertion starts with provenance. An unsigned field containing −1 gets
`invalidNumber`, while a boolean gets `malformedInput`. For malformed
exclusions retain both the field name and the zero-based element index.
Admission stops at that fault before any database attempt.

Read the dispatcher last. It chooses the decoder corresponding to a public tool.
That decoder may refuse an invalid shape before there is a business request to
execute. A successful decode still needs the application’s state and authority
checks.

```agda
  -- After duplicate detection, check all names before required values.
  -- Even during a database outage a blank learning project is a field
  -- correction. A zero count is an invalid number at that field.
  readTool : Tools.Tool → V.Value → Fault ⊎ Request
  readTool tool (V.object fields) with duplicateField fields
  ... | just name = inj₁ (Validation.fault (Validation.fieldKey name ∷ []) Validation.duplicate "field is repeated")
  ... | nothing with Validation.result (V.Object.checkKnown (allowedFields tool) fields)
  ...   | inj₁ failure = inj₁ failure
  ...   | inj₂ known = decode tool (V.Object.normalize fields)
  readTool tool _ = bad "Tool arguments must be an object."
```

## Which repair comes first inside a record?

A caller may need to highlight a specific input. If the second feedback
entry has no belief identifier, report `review.feedback[1].belief_id`.
Each decoder adds its own field or array index to the same fault. Replacing
it with a conversion error at `review` loses the location and can change
the code. In particular, an empty provenance reference is empty text.
A nonempty reference with surrounding spaces is malformed input.

At each object, reject unknown names in encounter order, then visit the
declared fields in decoder order. Visit array elements from left to right
only when their field is reached. A separate scan for positional arrays
would reject bad feedback before noticing a missing experience identifier.
Likewise the memory filter precedes the project filter in a belief list.
A set of supported names cannot express that choice.

Read a revision as a signed integer before selecting the record shape.
Zero requests creation, so even a null identity is an unsupported
combination. Every other signed value selects an update, which requires
the identity. Decide whether the revision can advance after decoding the
record. Checking its range earlier changes the first repair. In contrast,
an offset without a limit has no page to index. Reject that combination
before interpreting the offset, even when the supplied value is negative.

The laws below quantify over field views and failures. A failed child
stops the remainder of the record. The last two laws pin down the
precedence of competing faults independently of the later fields.

```agda
  open import Relation.Binary.PropositionalEquality using (_≡_; refl)

  missingRevisionFirst : ∀ raw r → L.reviewInput raw ≡ inj₂ r →
    readTool Tools.reviewExperience (V.object ((toList "review" , raw) ∷ [])) ≡
    inj₁ (Validation.fault (Validation.key "expected_review_revision" ∷ [])
      Validation.malformedInput "required field is missing")
  missingRevisionFirst raw r decoded rewrite decoded = refl

  unusableRevisionFirst : ∀ r n → Learning.expectedValid n ≡ false →
    admitReview r n ≡ inj₁ Learning.reviewRevisionFault
  unusableRevisionFirst r n invalid rewrite invalid = refl

  childFault : ∀ {A B : Set} name (child : V.Value → Fault ⊎ A)
    (rest : A → Fault ⊎ B) (fields : V.Object.View) raw failure →
    fields name ≡ just raw → child raw ≡ inj₁ failure →
    (V.required name child fields >>= rest) ≡
      inj₁ (Validation.prependPath (Validation.fieldKey name) failure)
  childFault name child rest fields raw failure presentRaw rejected
    rewrite presentRaw | rejected = refl

  memoryFirst : ∀ fields failure →
    memoryField (toList "memory_type") fields ≡ inj₁ failure →
    decode Tools.listBeliefs fields ≡ inj₁ failure
  memoryFirst fields failure rejected rewrite rejected = refl

  offsetNeedsPage : ∀ selected (fields : V.Object.View) kind raw →
    fields (toList "limit") ≡ nothing → fields (toList "offset") ≡ just raw →
    listRequestWith selected fields kind ≡ inj₁
      (Validation.fault (Validation.fieldKey (toList "offset") ∷ [])
        Validation.malformedInput "offset requires limit")
  offsetNeedsPage selected fields kind raw absent supplied
    rewrite absent | supplied = refl
```
