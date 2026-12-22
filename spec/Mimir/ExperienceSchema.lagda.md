# What makes an observation ready to record?

Capture the incident, action and outcome as one observation. An identifier alone
cannot tell a later reviewer what was tried.

An observation supplies an outcome but no meaningful action. Ask
the author to complete it.

Filling in a guessed action hides missing evidence from later
reviewers.

A run with unknown outcome remains useful evidence about what was attempted.
Encoding it as a failed run would turn uncertainty into a negative observation.
`Outcome` retains the distinction while `Experience` associates the account with its
evidence and referenced lessons.

```agda
{-# OPTIONS --safe #-}
-- Core experience contract and composition of source/assessment validation.
-- Serialization failures belong to the wire encoder contract.
module Mimir.ExperienceSchema where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map; _++_; concatMap)
open import Data.List.Properties using (≡-dec)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.Maybe using (Maybe)
open import Mimir.UUIDGroups using (UUID)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text
open import Mimir.Validation
open import Mimir.Collections
open import Data.Nat using (ℕ; suc; _≟_)
open import Mimir.SourceReview using (_≟Text_)
open import Mimir.LearningCandidates using (checkNonblank)
import Mimir.LearningSchema as Items
import Mimir.SourceReview as Sources
import Mimir.ReviewSchema as Reviews

data Outcome : Set where success failure unknown : Outcome

record Experience : Set where
  constructor experience
  field
    identity : UUID
    project context action : Text
    outcome : Outcome
    evidence : List Text
    beliefIDs : List UUID
    patternID : Maybe UUID
    items : List Items.LearningItem

HasEvidence : List Text → Set
HasEvidence = Any Nonblank

checkHasEvidence : ∀ evidence → Checked (HasEvidence evidence)
checkHasEvidence evidence = check (fault [] missingEvidence "provide evidence")
  (any? nonblank? evidence)

Valid : Experience → Set
Valid e = Items.ItemsValid (Experience.items e) ×
  (Nonblank (Experience.project e) ×
  (Nonblank (Experience.context e) ×
  (Nonblank (Experience.action e) ×
  Any Nonblank (Experience.evidence e))))

validate : ∀ e → Checked (Valid e)
validate e = combine (at (key "learning_items") (Items.validateItems (Experience.items e)))
  (combine (at (key "project") (checkNonblank (Experience.project e)))
  (combine (at (key "context") (checkNonblank (Experience.context e)))
  (combine (at (key "action") (checkNonblank (Experience.action e)))
    (at (key "evidence") (check (fault [] missingEvidence "describe the observation")
      (any? nonblank? (Experience.evidence e)))))))

```

## A decision for every item

Each experience carries observations as plain text. For example, a process can
exit successfully after running zero tests. Keep both facts in evidence. The
judge weighs the evidence and cites its indices. A caller-selected provenance
label cannot establish whether the test actually ran.

Number supplied items first and extracted items second, starting at zero.
The reviewer must explicitly list **exactly** the positions still unresolved
in ascending order and explain the uncertainty in the rationale. A generic
success message cannot silently skip a suggestion. Requiring a positive
assessment instead would force invented support when a suggestion is untried.

```agda
outstanding : ℕ → List UUID → List UUID → List ℕ
outstanding n assessed [] = []
outstanding n assessed (i ∷ rest) with Sources.idPresent i assessed
... | true = outstanding (suc n) assessed rest
... | false = n ∷ outstanding (suc n) assessed rest


allItemIDs : Experience → Reviews.Review → List UUID
allItemIDs e r = map Items.LearningItem.identity (Experience.items e ++ Reviews.Review.extracted r)

expected : Experience → Reviews.Review → List ℕ
expected e r = outstanding 0 (concatMap Items.Assessment.itemIDs (Reviews.Review.assessments r))
  (allItemIDs e r)

ReviewSourcesValid : Experience → Reviews.Review → Set
ReviewSourcesValid e r = Reviews.Review.unresolved r ≡ expected e r ×
  (Items.ItemsValid (Experience.items e ++ Reviews.Review.extracted r) ×
  (All (Sources.Quoted (Experience.evidence e)) (map Items.sourceProjection (Reviews.Review.extracted r)) ×
   All (Items.EvidenceValid (Experience.evidence e) (allItemIDs e r)) (Reviews.Review.assessments r)))

validateReviewSources : ∀ e r → Checked (ReviewSourcesValid e r)
validateReviewSources e r = combine
  (at (key "unresolved_items") (check (fault [] missingEvidence "account for every lesson")
    (≡-dec _≟_ (Reviews.Review.unresolved r) (expected e r))))
  (combine (at (key "extracted_items") (Items.validateItems (Experience.items e ++ Reviews.Review.extracted r)))
  (combine (allChecked (Sources.checkQuoted (Experience.evidence e)) (map Items.sourceProjection (Reviews.Review.extracted r)))
    (at (key "assessments") (allChecked (Items.validateEvidence (Experience.evidence e) (allItemIDs e r))
      (Reviews.Review.assessments r)))))

everyItemDecided : ∀ e r → ReviewSourcesValid e r → Reviews.Review.unresolved r ≡ expected e r
everyItemDecided e r (decisions , _) = decisions

validExperienceNeverRejected : ∀ e → Valid e → reported (validate e) ≡ []
validExperienceNeverRejected e = noFalseRejection (validate e)

validSourceReviewNeverRejected : ∀ e r → ReviewSourcesValid e r →
  reported (validateReviewSources e r) ≡ []
validSourceReviewNeverRejected e r = noFalseRejection (validateReviewSources e r)
```
