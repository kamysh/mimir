# Can two items in one submission reuse an identity?

Check the whole set of item reservations. One collision makes the proposed
ownership assignment ambiguous even when all earlier items were free.

Keep each reported statement tied to its source, author and identity. Check
citations against the original text. A correction must preserve the provenance of
a retained item. Reject reuse of its identity for a different statement, including
when importing older history.

**Example.** A reviewer attributes a warning to the operator, but the cited
sentence belongs to the evaluator. Matching words alone cannot justify the
attribution. Correct the source reference before accepting the assessment.

**Tradeoffs.** Matching only the text makes imports easier. Repeated phrases would
let statements move between speakers. Tracking ownership requires durable
identifiers and allows later readers to check attribution.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Both recording and review extraction reserve item provenance through this
-- batch. A later conflict returns no partial registry for publication. Stable
-- identity, source and actor survive correction and removal from active views.
module Mimir.ItemOwnerBatch where

open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (just)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)
open import Mimir.LearningSchema using (LearningItem)
open import Mimir.Validation using (Fault)
import Mimir.ItemOwners as Owners

owner : UUID → LearningItem → Owners.Owner
owner experience item = experience , LearningItem.reference item , LearningItem.actor item

data Batch (experience : UUID) : Owners.Registry → List LearningItem → Owners.Registry → Set where
  done : ∀ before → Batch experience before [] before
  next : ∀ {before item rest middle after} →
    Owners.reserve before (LearningItem.identity item) (owner experience item) ≡ Owners.reserved middle →
    Batch experience middle rest after → Batch experience before (item ∷ rest) after

Prepared : UUID → Owners.Registry → List LearningItem → Set
Prepared experience before items = Σ Owners.Registry (Batch experience before items)

prepare : ∀ experience before items → Fault ⊎ Prepared experience before items
prepare experience before [] = inj₂ (before , done before)
prepare experience before (item ∷ rest)
  with Owners.reserve before (LearningItem.identity item) (owner experience item) in accepted
... | Owners.refused failure = inj₁ failure
... | Owners.reserved middle with prepare experience middle rest
...   | inj₁ failure = inj₁ failure
...   | inj₂ (after , remaining) = inj₂ (after , next accepted remaining)

acceptedPreserves : ∀ before identity proposedOwner after →
  Owners.reserve before identity proposedOwner ≡ Owners.reserved after → ∀ key old →
  before key ≡ just old → after key ≡ just old
acceptedPreserves before identity proposedOwner after accepted key old original with key ≟UUID identity
... | yes refl = trans (sym (cong (λ outcome → Owners.after before outcome identity) accepted)) (Owners.existingOwnershipImmutable before identity old proposedOwner original)
... | no different = trans (sym (cong (λ outcome → Owners.after before outcome key) accepted)) (trans (Owners.noOtherItemChanges before identity key proposedOwner different) original)

batchPreserves : ∀ {experience before items after} → Batch experience before items after →
  ∀ key old → before key ≡ just old → after key ≡ just old
batchPreserves (done before) key old original = original
batchPreserves {experience} {before} (next {item = item} accepted remaining) key old original = batchPreserves remaining key old
  (acceptedPreserves before (LearningItem.identity item)
   (owner experience item) _ accepted key old original)

Owns : UUID → Owners.Registry → LearningItem → Set
Owns experience registry item = registry (LearningItem.identity item) ≡ just (owner experience item)

allOwned : ∀ {experience before items after} → Batch experience before items after →
  All (Owns experience after) items
allOwned (done before) = []
allOwned {experience} {before} (next {item = item} accepted remaining) = batchPreserves remaining _ _
  (Owners.acceptedOwnsItem before (LearningItem.identity item)
   (owner experience item) _ accepted)
  ∷ allOwned remaining

unmentionedUnchanged : ∀ {experience before items after} → Batch experience before items after →
  ∀ key → All (λ item → key ≢ LearningItem.identity item) items → after key ≡ before key
unmentionedUnchanged (done before) key [] = refl
unmentionedUnchanged {experience} {before} (next {item = item} accepted remaining) key (different ∷ differences) = trans (unmentionedUnchanged remaining key differences)
  (trans
   (sym (cong (λ outcome → Owners.after before outcome key) accepted))
   (Owners.noOtherItemChanges before (LearningItem.identity item) key
    (owner experience item) different))
```
