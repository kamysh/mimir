# Which inputs describe a complete learning request?

Decode the complete request before issuing a learning operation. A valid incident
identifier cannot compensate for a malformed contribution at the end.

A request contains a valid observation but omits its expected
revision. The caller must supply the concurrency condition.

Defaulting to a guessed revision hides the distinction between
creation and correction.

Each record must be an object, including an element of a list. For
example, `feedback[1]` must name its belief, verdict and weight. A list
of three values in field order risks changing meaning when fields move.
`positionalRecordRejected` closes that alternative for every schema.
`readArray` keeps the failing index. This applies before a proposed
review can write anything, including during local judge validation.

The state readers `experience` and `review` project stored rows onto the
common history fields. For example, an accepted row can contain a nested
`proposal` and its review carries a `decision` and `evidence_index`.
Older rows lack these fields. Rejecting additional contract 5 fields on
read would make successful submissions unreadable. Allowing this projection
on write would admit empty decisions. Only `experienceInput` and
`reviewInput` decode new submissions. The decision rules are in
[Structured learning](StructuredLearning.lagda.md).

The wire format can name an existing target directly or refer to a proposed
candidate. Converting every name to a UUID during JSON parsing would reject a
perfectly valid forward reference. `target` and the feedback and link readers
preserve the alternatives until resolution. Compare `experienceInput` with
`reviewInput` to see which identities are supplied at each boundary.

```agda
{-# OPTIONS --safe #-}
-- Complete typed learning request decoding, including nested records and
-- default/null/unknown-field distinctions. Stored responses require IDs;
-- public inputs retain optional IDs and keys until locked allocation. The
-- resulting canonical payload passes ExperienceSchema/ReviewSchema checks
-- inside the same operation before its proposed world is published.
module Mimir.LearningWire where

open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Unit using (⊤; tt)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; _×_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
import Mimir.Text as T
import Mimir.StructuredLearning as S
import Mimir.Binary64 as B
open import Data.Rational using (ℚ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.String using (String; toList)
open import Mimir.Validation using (Fault; fault; key; unsupportedCombination)
open import Mimir.RecordDecoding using (_>>=_; mapResult; readRecord; readArray)
open import Mimir.PublicInput
import Mimir.StructuredValue as V
import Mimir.JsonObjects as Objects
import Mimir.StandardLibrary as Conversion
import Mimir.ExperienceSchema as X
import Mimir.ReviewSchema as R
import Mimir.LearningSchema as L
import Mimir.LearningCandidates as C
import Mimir.NumericValidation as N
import Mimir.CandidateWire as Candidate
import Mimir.IndependentProvenance as Origin
import Mimir.LearningInput as Input

recordOf : ∀ {A : Set} → List String → (V.Object.View → Fault ⊎ A) → V.Value → Fault ⊎ A
recordOf names = readRecord Objects.forbid Objects.rejectKnownRepeated (map toList names)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

positionalRecordRejected : ∀ {A : Set} names (decode : V.Object.View → Fault ⊎ A) elements →
  recordOf names decode (V.array elements) ≡ inj₁ (fault [] Mimir.Validation.malformedInput "expected an object")
positionalRecordRejected names decode elements = refl

outcome : V.Value → Fault ⊎ X.Outcome
outcome = enum (("success" , X.success) ∷ ("failure" , X.failure) ∷ ("unknown" , X.unknown) ∷ [])

kind : V.Value → Fault ⊎ L.Kind
kind = enum (("estimate" , L.estimate) ∷ ("decision" , L.decision) ∷ ("suggestion" , L.suggestion) ∷ [])

verdict : V.Value → Fault ⊎ R.Verdict
verdict = enum (("support" , R.support) ∷ ("defeat" , R.defeat) ∷ [])

relation : V.Value → Fault ⊎ R.Relation
relation = enum (("Supports" , R.supports) ∷ ("Defeats" , R.defeats) ∷
  ("Causes" , R.causes) ∷ ("Contradicts" , R.contradicts) ∷ [])

origin : V.Value → Fault ⊎ Origin.Provenance
origin = recordOf ("basis" ∷ "reference" ∷ []) (λ fields →
  required "basis" (enum (("user_instruction" , Origin.userInstruction) ∷ ("document" , Origin.document) ∷ [])) fields >>= λ basis →
  required "reference" V.asString fields >>= λ reference → inj₂ (Origin.provenance basis reference))

```

## One identity per target

An assessment names either an existing belief or a candidate in this review.
For example, a valid belief ID plus a misspelled candidate key is ambiguous.
Trying the ID first would silently discard the key. Reject the entire object
instead. This costs one correction and preserves the author's choice. Each
alternative accepts exactly its own field. A missing axis value still denotes
an unresolved assessment with zero weight. Advertise that option explicitly.

```agda
target : Conversion.Contract → V.Value → Fault ⊎ L.Target
target conversion raw with view raw (toList "belief_id")
... | just _ = recordOf ("belief_id" ∷ []) (λ fields →
  mapResult L.existing (required "belief_id" (readUUID conversion) fields)) raw
... | nothing = recordOf ("candidate_key" ∷ []) (λ fields →
  mapResult L.candidate (required "candidate_key" V.asString fields)) raw

module Decode (conversion : Conversion.Contract) (sizeMaximum : ℕ) where
  open Numbers conversion

  prediction : V.Value → Fault ⊎ L.Prediction
  prediction = recordOf ("quantity" ∷ "value" ∷ "unit" ∷ "probability" ∷ "lower" ∷ "upper" ∷
    "horizon" ∷ "recorded_at" ∷ "inferred" ∷ []) (λ fields →
    required "quantity" V.asString fields >>= λ quantity →
    required "value" number fields >>= λ value →
    required "unit" V.asString fields >>= λ unit →
    optional "probability" number fields >>= λ probability →
    optional "lower" number fields >>= λ lower →
    optional "upper" number fields >>= λ upper →
    required "horizon" V.asString fields >>= λ horizon →
    required "recorded_at" V.asString fields >>= λ recorded →
    required "inferred" V.asBoolean fields >>= λ inferred →
    inj₂ (L.prediction quantity unit horizon recorded value probability lower upper inferred))

  item : V.Value → Fault ⊎ L.LearningItem
  -- Stored responses require the assigned ID and retain the optional key.
  item = recordOf ("id" ∷ "key" ∷ "kind" ∷ "actor" ∷ "statement" ∷ "conditions" ∷ "predictions" ∷ [])
    (λ fields → required "id" uuid fields >>= λ id → optional "key" V.asString fields >>= λ localKey →
    required "kind" kind fields >>= λ kind →
    required "actor" V.asString fields >>= λ actor →
    required "statement" V.asString fields >>= λ statement → required "conditions" V.asString fields >>= λ conditions →
    defaulted "predictions" [] (readArray prediction) fields >>= λ predictions →
    inj₂ (L.learningItem id localKey kind actor statement conditions predictions))

  itemInput : V.Value → Fault ⊎ Input.Item
  itemInput = recordOf ("id" ∷ "key" ∷ "kind" ∷ "actor" ∷ "statement" ∷ "conditions" ∷ "predictions" ∷ [])
    (λ fields → optional "id" uuid fields >>= λ id → optional "key" V.asString fields >>= λ localKey →
    required "kind" kind fields >>= λ kind →
    required "actor" V.asString fields >>= λ actor →
    required "statement" V.asString fields >>= λ statement → required "conditions" V.asString fields >>= λ conditions →
    defaulted "predictions" [] (readArray prediction) fields >>= λ predictions →
    inj₂ (Input.item id localKey kind actor statement conditions predictions))

  axis : V.Value → Fault ⊎ N.Axis
  axis = recordOf ("value" ∷ "weight" ∷ []) (λ fields →
    optional "value" number fields >>= λ value → required "weight" number fields >>= λ weight → inj₂ (N.axis value weight))

  assessment : V.Value → Fault ⊎ L.Assessment
  -- ItemAllocation resolves item_keys to item_ids before this canonical read.
  assessment = recordOf ("target" ∷ "scope" ∷ "rubric" ∷ "correctness" ∷ "usefulness" ∷ "evidence_indices" ∷
    "item_ids" ∷ "rationale" ∷ []) (λ fields →
    required "target" (target conversion) fields >>= λ target → required "scope" V.asString fields >>= λ scope →
    required "rubric" V.asString fields >>= λ rubric → required "correctness" axis fields >>= λ correctness →
    required "usefulness" axis fields >>= λ usefulness →
    required "evidence_indices" (readArray (unsigned sizeMaximum)) fields >>= λ evidence →
    defaulted "item_ids" [] (readArray uuid) fields >>= λ items → required "rationale" V.asString fields >>= λ rationale →
    inj₂ (L.assessment target scope rubric rationale correctness usefulness evidence items))

  assessmentInput : V.Value → Fault ⊎ Input.Assessment
  assessmentInput = recordOf ("target" ∷ "scope" ∷ "rubric" ∷ "correctness" ∷ "usefulness" ∷ "evidence_indices" ∷
    "item_ids" ∷ "item_keys" ∷ "rationale" ∷ []) (λ fields →
    required "target" (target conversion) fields >>= λ target → required "scope" V.asString fields >>= λ scope →
    required "rubric" V.asString fields >>= λ rubric → required "correctness" axis fields >>= λ correctness →
    required "usefulness" axis fields >>= λ usefulness →
    required "evidence_indices" (readArray (unsigned sizeMaximum)) fields >>= λ evidence →
    defaulted "item_ids" [] (readArray uuid) fields >>= λ items → required "rationale" V.asString fields >>= λ rationale →
    defaulted "item_keys" [] (readArray V.asString) fields >>= λ names →
    inj₂ (Input.assessment (L.assessment target scope rubric rationale correctness usefulness evidence items) names))

  experience : V.Value → Fault ⊎ X.Experience
  experience = recordOf ("proposal" ∷ "id" ∷ "project" ∷ "context" ∷ "action" ∷ "outcome" ∷ "evidence" ∷
    "belief_ids" ∷ "pattern_id" ∷ "learning_items" ∷ []) (λ fields →
    required "id" uuid fields >>= λ id → required "project" V.asString fields >>= λ project →
    required "context" V.asString fields >>= λ context → required "action" V.asString fields >>= λ action →
    required "outcome" outcome fields >>= λ outcome →
    required "evidence" (readArray V.asString) fields >>= λ evidence →
    defaulted "belief_ids" [] (readArray uuid) fields >>= λ beliefs → optional "pattern_id" uuid fields >>= λ patternID →
    defaulted "learning_items" [] (readArray item) fields >>= λ items →
    inj₂ (X.experience id project context action outcome evidence beliefs patternID items))

  newExperienceIdentity : V.Object.View → Fault ⊎ ⊤
  newExperienceIdentity fields with fields (toList "id")
  ... | nothing = inj₂ tt
  ... | just _ = inj₁ (fault (key "id" ∷ []) unsupportedCombination "Remove experience.id to create an experience. PostgreSQL assigns the UUID in the response.")

  nonempty : ∀ {A : Set} → List A → Fault ⊎ (A × List A)
  nonempty [] = inj₁ (fault [] unsupportedCombination "Supply a nonempty array.")
  nonempty (x ∷ xs) = inj₂ (x , xs)

  content : V.Value → Fault ⊎ S.Field
  content raw = V.asString raw >>= checked
    where
    checked : T.Text → Fault ⊎ S.Field
    checked text with T.nonblank? text
    ... | no _ = inj₁ (fault [] unsupportedCombination "Supply nonblank text.")
    ... | yes proof = inj₂ (text , proof)

  measured : V.Value → Fault ⊎ ℚ
  measured raw = number raw >>= finiteValue
    where
    finiteValue : B.Number → Fault ⊎ ℚ
    finiteValue (B.finite n) = inj₂ (B.value n)
    finiteValue _ = inj₁ (fault [] unsupportedCombination "Supply a finite measurement.")

  data Tag : Set where metric delta check failed response exception : Tag

  typed : V.Value → Tag → Fault ⊎ S.Evidence
  typed raw metric = recordOf ("type" ∷ "metric" ∷ "value" ∷ "unit" ∷ "conditions" ∷ []) (λ fields →
    required "metric" content fields >>= λ f0 →
    required "value" measured fields >>= λ f1 →
    required "unit" content fields >>= λ f2 →
    required "conditions" content fields >>= λ f3 →
    inj₂ (S.measurement f0 f1 f2 f3)) raw
  typed raw delta = recordOf ("type" ∷ "metric" ∷ "baseline" ∷ "result" ∷ "unit" ∷ "conditions" ∷ []) (λ fields →
    required "metric" content fields >>= λ f0 →
    required "baseline" measured fields >>= λ f1 →
    required "result" measured fields >>= λ f2 →
    required "unit" content fields >>= λ f3 →
    required "conditions" content fields >>= λ f4 →
    inj₂ (S.comparison f0 f1 f2 f3 f4)) raw
  typed raw check = recordOf ("type" ∷ "property" ∷ "method" ∷ "expected" ∷ "actual" ∷ []) (λ fields →
    required "property" content fields >>= λ f0 →
    required "method" content fields >>= λ f1 →
    required "expected" content fields >>= λ f2 →
    required "actual" content fields >>= λ f3 →
    inj₂ (S.verification f0 f1 f2 f3)) raw
  typed raw failed = recordOf ("type" ∷ "operation" ∷ "error" ∷ "diagnostic" ∷ []) (λ fields →
    required "operation" content fields >>= λ f0 →
    required "error" content fields >>= λ f1 →
    required "diagnostic" content fields >>= λ f2 →
    inj₂ (S.fault f0 f1 f2)) raw
  typed raw response = recordOf ("type" ∷ "decision" ∷ "feedback" ∷ []) (λ fields →
    required "decision" content fields >>= λ f0 →
    required "feedback" content fields >>= λ f1 →
    inj₂ (S.userFeedback f0 f1)) raw
  typed raw exception = recordOf ("type" ∷ "claim" ∷ "conditions" ∷ "observation" ∷ []) (λ fields →
    required "claim" content fields >>= λ f0 →
    required "conditions" content fields >>= λ f1 →
    required "observation" content fields >>= λ f2 →
    inj₂ (S.counterexample f0 f1 f2)) raw

  evidenceEntry : V.Value → Fault ⊎ S.Evidence
  evidenceEntry raw = V.asObject raw >>= λ fields →
    required "type" (enum (("measurement" , metric) ∷ ("comparison" , delta) ∷ ("verification" , check) ∷ ("failure" , failed) ∷ ("user_feedback" , response) ∷ ("counterexample" , exception) ∷ []))
      (V.Object.normalize fields) >>= typed raw

  observed : S.Outcome → X.Outcome
  observed S.success = X.success
  observed S.failure = X.failure

  experienceInput : ∀ {I : Set} → (V.Object.View → Fault ⊎ I) → V.Value → Fault ⊎ Input.ExperienceOf I
  experienceInput readIdentity = recordOf ("id" ∷ "project" ∷ "problem" ∷ "conditions" ∷ "decision" ∷ "reasoning" ∷
    "expectation" ∷ "observation" ∷ "outcome" ∷ "lesson" ∷ "applicability" ∷ "evidence" ∷ "belief_ids" ∷ "pattern_id" ∷ []) (λ fields →
    readIdentity fields >>= λ id → required "project" content fields >>= λ project →
    required "problem" content fields >>= λ problem →
    required "conditions" (readArray content) fields >>= nonempty >>= λ conditions →
    required "decision" content fields >>= λ decision → required "reasoning" content fields >>= λ reasoning →
    required "expectation" content fields >>= λ expectation → required "observation" content fields >>= λ observation →
    required "outcome" (enum (("success" , S.success) ∷ ("failure" , S.failure) ∷ [])) fields >>= λ result →
    required "lesson" content fields >>= λ lesson → required "applicability" content fields >>= λ scope →
    required "evidence" (readArray evidenceEntry) fields >>= nonempty >>= λ evidence →
    defaulted "belief_ids" [] (readArray uuid) fields >>= λ beliefs → optional "pattern_id" uuid fields >>= λ patternID →
    inj₂ (Input.experience (S.proposal project problem conditions decision reasoning expectation observation result lesson scope
      (proj₁ evidence) (proj₂ evidence) patternID) id (proj₁ project) (proj₁ problem) (proj₁ decision) (observed result)
      (map summary (proj₁ evidence ∷ proj₂ evidence)) beliefs patternID []))
    where
    summary : S.Evidence → T.Text
    summary (S.measurement m _ _ _) = proj₁ m
    summary (S.comparison m _ _ _ _) = proj₁ m
    summary (S.verification _ _ _ actual) = proj₁ actual
    summary (S.fault _ _ diagnostic) = proj₁ diagnostic
    summary (S.userFeedback _ feedbackText) = proj₁ feedbackText
    summary (S.counterexample _ _ observation) = proj₁ observation

  feedback : V.Value → Fault ⊎ R.Feedback
  feedback = recordOf ("belief_id" ∷ "verdict" ∷ "weight" ∷ []) (λ fields →
    required "belief_id" uuid fields >>= λ id → required "verdict" verdict fields >>= λ verdict →
    required "weight" number fields >>= λ weight → inj₂ (R.feedback id verdict weight))

  link : V.Value → Fault ⊎ R.Link
  link = recordOf ("from_id" ∷ "to_id" ∷ "relation" ∷ "weight" ∷ []) (λ fields →
    required "from_id" uuid fields >>= λ from → required "to_id" uuid fields >>= λ to →
    required "relation" relation fields >>= λ relation → required "weight" number fields >>= λ weight →
    inj₂ (R.link from to relation weight))

  candidateFeedback : V.Value → Fault ⊎ R.CandidateFeedback
  candidateFeedback = recordOf ("target" ∷ "verdict" ∷ "weight" ∷ []) (λ fields →
    required "target" (target conversion) fields >>= λ target → required "verdict" verdict fields >>= λ verdict →
    required "weight" number fields >>= λ weight → inj₂ (R.candidateFeedback target verdict weight))

  candidateLink : V.Value → Fault ⊎ R.CandidateLink
  candidateLink = recordOf ("from" ∷ "to" ∷ "relation" ∷ "weight" ∷ []) (λ fields →
    required "from" (target conversion) fields >>= λ from → required "to" (target conversion) fields >>= λ to →
    required "relation" relation fields >>= λ relation → required "weight" number fields >>= λ weight →
    inj₂ (R.candidateLink from to relation weight))

  reviewChoice : V.Value → Fault ⊎ S.Choice
  reviewChoice = (enum (("accept" , S.accept) ∷ ("reinforce" , S.reinforce) ∷ ("confirm" , S.support) ∷ ("contradict" , S.defeat) ∷
      ("reject" , S.unsupported) ∷ ("duplicate" , S.redundant) ∷ []))

  review : V.Value → Fault ⊎ R.Review
  review = recordOf ("decision" ∷ "evidence_index" ∷ "experience_id" ∷ "experience_revision" ∷ "reviewer" ∷ "rationale" ∷ "feedback" ∷ "links" ∷
    "superseded_beliefs" ∷ "candidates" ∷ "candidate_feedback" ∷ "candidate_links" ∷ "assessments" ∷
    "extracted_items" ∷ "unresolved_items" ∷ []) (λ fields →
    required "experience_id" uuid fields >>= λ id → required "experience_revision" i64 fields >>= λ revision →
    required "reviewer" V.asString fields >>= λ reviewer → required "rationale" V.asString fields >>= λ rationale →
    defaulted "feedback" [] (readArray feedback) fields >>= λ feedbacks →
    optional "decision" reviewChoice fields >>= λ selected →
    optional "evidence_index" (unsigned sizeMaximum) fields >>= λ cited →
    defaulted "links" [] (readArray link) fields >>= λ links →
    defaulted "superseded_beliefs" [] (readArray uuid) fields >>= λ superseded →
    defaulted "candidates" [] (readArray (Candidate.decode conversion Objects.rejectKnownRepeated)) fields >>= λ candidates →
    defaulted "candidate_feedback" [] (readArray candidateFeedback) fields >>= λ candidateFeedbacks →
    defaulted "candidate_links" [] (readArray candidateLink) fields >>= λ candidateLinks →
    defaulted "assessments" [] (readArray assessment) fields >>= λ assessments →
    defaulted "extracted_items" [] (readArray item) fields >>= λ extracted →
    defaulted "unresolved_items" [] (readArray (unsigned sizeMaximum)) fields >>= λ coverage →
    inj₂ (R.review id revision reviewer rationale feedbacks links superseded candidates
      candidateFeedbacks candidateLinks assessments extracted coverage selected cited))

  reviewInput : V.Value → Fault ⊎ Input.Review
  reviewInput = recordOf ("experience_id" ∷ "experience_revision" ∷ "reviewer" ∷ "rationale" ∷ "decision" ∷
    "evidence_index" ∷ "feedback" ∷ "candidates" ∷ []) (λ fields →
    required "experience_id" uuid fields >>= λ id → required "experience_revision" i64 fields >>= λ revision →
    required "reviewer" V.asString fields >>= λ reviewer → required "rationale" V.asString fields >>= λ rationale →
    required "decision" reviewChoice fields >>= λ choice →
    optional "evidence_index" (unsigned sizeMaximum) fields >>= λ citation →
    defaulted "feedback" [] (readArray feedback) fields >>= λ feedbacks →
    defaulted "candidates" [] (readArray (Candidate.decode conversion Objects.rejectKnownRepeated)) fields >>= λ candidates →
    inj₂ (Input.review choice citation id revision reviewer rationale feedbacks [] [] candidates [] [] [] [] []))
```
