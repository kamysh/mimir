# How can a long belief be indexed without losing its ending?

A BGE input has 512 positions. Reserve a start and an end marker in
each window. Tokenize once without padding or truncation. For 1,160
content tokens the windows carry 510, 510 and 140 tokens. Cutting off
the suffix loses the conclusion. Overlapping windows give some words
extra votes. Instead advance by exactly the number taken. Keep the
original text and one owner in the database.

Use the same rule for queries. The local encoder revision
`BAAI/bge-base-en-v1.5/windows-mean-v1` adds the hidden states of all
unmasked positions, including both markers in each window, and divides
by their total count. This preserves the original single-window mean.
A short final window has proportionally less influence. The model
supplies the vectors. A failed window invalidates the entire result.

```agda
{-# OPTIONS --safe #-}
module Mimir.EncoderWindows where

open import Data.Nat using (ℕ; suc)
open import Data.List using (List; []; _∷_; _++_; take; drop; concat; map; length)
open import Data.List.Properties using (take++drop≡id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)

-- The terminal case carries no payload. The encoder still emits one
-- marker pair when the whole input tokenizes to the empty list.
data Partition {A : Set} (width : ℕ) : List A → List (List A) → Set where
  end : Partition width [] []
  next : ∀ x xs {rest} → Partition width (drop (suc width) (x ∷ xs)) rest →
    Partition width (x ∷ xs) (take (suc width) (x ∷ xs) ∷ rest)

lossless : ∀ {A width} {xs : List A} {parts} → Partition width xs parts → concat parts ≡ xs
lossless end = refl
lossless {width = w} (next x xs tail) =
  trans (cong (take (suc w) (x ∷ xs) ++_) (lossless tail)) (take++drop≡id (suc w) (x ∷ xs))

local : List ℕ → List (List ℕ) → Set
local = Partition 509

withMarkers : ∀ {A : Set} → A → A → List (List A) → List (List A)
withMarkers first last [] = (first ∷ last ∷ []) ∷ []
withMarkers first last groups@(_ ∷ _) = map (λ xs → first ∷ (xs ++ (last ∷ []))) groups

-- A mean is represented by its ordered summands and denominator.
-- Padding is absent from the model's unmasked output.
open import Data.Product using (_×_; _,_)
mean : ∀ {A : Set} → List (List A) → List A × ℕ
mean output = concat output , length (concat output)
```
