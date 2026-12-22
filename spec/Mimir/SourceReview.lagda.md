# Learning item identities and literal evidence

Two equal statements can represent different lessons. Allocate identities
independently and refuse repeated identities within one experience revision.
A new quotation must occur in at least one evidence string. Joining strings
before matching could invent a sentence spanning two unrelated observations.

```agda
{-# OPTIONS --safe #-}
-- Referential and quotation integrity for a review. Learning-item/prediction
-- field validation and numeric assessment validation are separate conjuncts.
-- The checks enforce accountability for declared items. They cannot prove that
-- an LLM found every semantically interesting sentence.
module Mimir.SourceReview where

open import Data.Bool using (Bool; true; false)
open import Data.Char using (Char; _≟_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; length; map)
open import Data.List.Properties using (≡-dec)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ) renaming (_≟_ to _≟ℕ_)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Mimir.Text
open import Mimir.Validation
open import Mimir.SourceText
open Matching Char _≟_

_≟Text_ = ≡-dec _≟_

record Item : Set where
  constructor item
  field identity : UUID; statement : Text

idPresent : UUID → List UUID → Bool
idPresent id [] = false
idPresent id (candidate ∷ rest) with id ≟UUID candidate
... | yes _ = true
... | no _ = idPresent id rest

boolTrue? : (value : Bool) → Dec (value ≡ true)
boolTrue? true = yes refl
boolTrue? false = no (λ ())

data Fresh : List UUID → List Item → Set where
  done : ∀ {existing} → Fresh existing []
  next : ∀ {existing i rest} → idPresent (Item.identity i) existing ≡ false →
    Fresh (Item.identity i ∷ existing) rest → Fresh existing (i ∷ rest)

fresh? : ∀ existing items → Dec (Fresh existing items)
fresh? existing [] = yes done
fresh? existing (i ∷ rest) with idPresent (Item.identity i) existing in seen
... | true = no (λ { (next absent _) → trueNotFalse (trans (sym seen) absent) })
  where
  trueNotFalse : true ≢ false
  trueNotFalse ()
... | false with fresh? (Item.identity i ∷ existing) rest
...   | yes proof = yes (next seen proof)
...   | no notFresh = no (λ { (next _ proof) → notFresh proof })

false? : ∀ b → Dec (b ≡ false)
false? false = yes refl
false? true = no (λ ())


open import Data.List.Relation.Unary.Any using (Any)
open import Mimir.Collections using (any?)

Quoted : List Text → Item → Set
Quoted evidence i = Any (Contains (Item.statement i)) evidence

checkQuoted : ∀ evidence i → Checked (Quoted evidence i)
checkQuoted evidence i = check (fault [] quotationMismatch "quote one evidence entry")
  (any? (contains? (Item.statement i)) evidence)
```
