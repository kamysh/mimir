# Distinct names

A repeated name would make references ambiguous. Test exact equality after rejecting blank names.

```agda
{-# OPTIONS --safe #-}
module Mimir.SourceSchema where

open import Data.Char using (Char; _≟_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; length; map)
open import Data.List.Properties using (≡-dec)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≤_; _≤?_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Mimir.Text
open import Mimir.Validation

NamedText : Text → Set
NamedText = Nonblank

checkNamed : (text : Text) → Checked (NamedText text)
checkNamed text = check
  (fault [] emptyText "text must contain a non-whitespace character") (nonblank? text)

-- Distinctness is checked on the exact name, without trimming or
-- case folding. Whitespace validation does not change source identity.
NotPresent : Text → List Text → Set
NotPresent reference references = All (λ other → reference ≢ other) references

notPresent? : ∀ reference references → Dec (NotPresent reference references)
notPresent? reference [] = yes []
notPresent? reference (other ∷ rest) with ≡-dec _≟_ reference other
... | yes same = no (λ { (notSame ∷ _) → notSame same })
... | no different with notPresent? reference rest
...   | yes proof = yes (different ∷ proof)
...   | no impossible = no (λ { (_ ∷ proof) → impossible proof })

data Distinct : List Text → Set where
  empty : Distinct []
  more : ∀ {reference rest} → NotPresent reference rest → Distinct rest →
    Distinct (reference ∷ rest)

distinct? : ∀ references → Dec (Distinct references)
distinct? [] = yes empty
distinct? (reference ∷ rest) with notPresent? reference rest
... | no impossible = no (λ { (more p _) → impossible p })
... | yes p with distinct? rest
...   | yes q = yes (more p q)
...   | no impossible = no (λ { (more _ q) → impossible q })

```
