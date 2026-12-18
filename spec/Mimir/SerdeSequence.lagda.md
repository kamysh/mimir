# Which positions may be omitted in an ordered input?

Mimir uses named fields for records and ordered arrays for repeated
values. A missing `exclude_ids` field can default to an empty list. If
the field is present and its second UUID is malformed, ignoring that
entry could schedule work that the caller explicitly excluded. Reject
the whole array and report index 1. Every successfully decoded element
must correspond to the input at that position, including repeated values.

A general positional record visitor would let each field choose a type
and a default. That is useful for tuples but would give these callers
choices their schemas never offer. `RecordDecoding.readArray` uses the
same element decoder throughout. `Admitted` relates both lists one
constructor at a time. `admittedElements` rules out dropping, inserting
or reordering entries independently of the supplied element decoder.

```agda
{-# OPTIONS --safe #-}
module Mimir.SerdeSequence where

open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; suc)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.StructuredValue using (Value)
open import Mimir.Validation using (Fault; prependPath; index)

module _ {A : Set} where
  prepend : A → Fault ⊎ List A → Fault ⊎ List A
  prepend x (inj₁ err) = inj₁ err
  prepend x (inj₂ xs) = inj₂ (x ∷ xs)

  readElementsFrom : ℕ → (Value → Fault ⊎ A) → List Value → Fault ⊎ List A
  readElementsFrom offset decode [] = inj₂ []
  readElementsFrom offset decode (raw ∷ rest) with decode raw
  ... | inj₁ failure = inj₁ (prependPath (index offset) failure)
  ... | inj₂ value = prepend value (readElementsFrom (suc offset) decode rest)

  data Admitted (decode : Value → Fault ⊎ A) : List Value → List A → Set where
    empty : Admitted decode [] []
    more : ∀ {raw rest x xs} → decode raw ≡ inj₂ x → Admitted decode rest xs →
      Admitted decode (raw ∷ rest) (x ∷ xs)

  admittedElements : ∀ offset decode input values →
    readElementsFrom offset decode input ≡ inj₂ values → Admitted decode input values
  admittedElements offset decode [] _ refl = empty
  admittedElements offset decode (raw ∷ rest) values proof with decode raw in first
  ... | inj₁ _ = impossible proof
    where
    impossible : ∀ {f : Fault} → (_≡_ {A = Fault ⊎ List A} (inj₁ f) (inj₂ values)) → Admitted decode (raw ∷ rest) values
    impossible ()
  ... | inj₂ x with readElementsFrom (suc offset) decode rest in remaining | proof
  ...   | inj₁ _ | ()
  ...   | inj₂ xs | refl = more first (admittedElements (suc offset) decode rest xs remaining)
```
