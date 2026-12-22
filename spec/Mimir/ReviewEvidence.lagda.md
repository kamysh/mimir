# What can the judge cite?

Keep each evidence position, including repeated sentences. A successful command can demonstrate execution while leaving the benefit unknown. The judge evaluates relevance, credibility and sufficiency from the actual text. A caller label cannot establish any of them.

```agda
{-# OPTIONS --safe #-}
module Mimir.ReviewEvidence where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Mimir.ExperienceSchema using (Experience)
open import Mimir.Text using (Text; nonblank)

record Entry : Set where
  constructor entry
  field index : ℕ
        present : Bool
enumerate : ℕ → List Text → List Entry
enumerate _ [] = []
enumerate position (text ∷ rest) =
  entry position (nonblank text) ∷ enumerate (suc position) rest

entries : Experience → List Entry
entries e = enumerate zero (Experience.evidence e)

sameSize : ∀ position evidence →
  length (enumerate position evidence) ≡ length evidence
sameSize _ [] = refl
sameSize position (_ ∷ rest) = cong suc (sameSize (suc position) rest)

advance : ∀ {A : Set} → ℕ → List A → List A
advance zero xs = xs
advance (suc n) [] = []
advance (suc n) (_ ∷ rest) = advance n rest

skip : ℕ → ℕ → ℕ
skip zero start = start
skip (suc n) start = skip n (suc start)

preservesEveryPosition : ∀ offset start evidence →
  advance offset (enumerate start evidence) ≡ enumerate (skip offset start) (advance offset evidence)
preservesEveryPosition zero _ _ = refl
preservesEveryPosition (suc _) _ [] = refl
preservesEveryPosition (suc n) start (_ ∷ rest) = preservesEveryPosition n (suc start) rest
```
