# Which matches reach the reader first?

Decide eligibility before taking the highest ranked matches. Filtering after the
limit can return no results even when a valid lower-ranked match exists.

With one place available, a high-scoring ineligible result must
leave room for the next eligible match.

Filtering after taking one is cheaper but can return an empty
page despite a usable match.

A word hit, a vector distance and a prior probability use different scales. Adding
their raw values would make the ranking depend on arbitrary units. Each signal
orders beliefs first. Combining positions instead makes a strong showing in several
lists valuable, at the cost of forgetting the size of the gap between neighbouring
entries.

```agda
{-# OPTIONS --safe #-}
-- Dependency operations are explicit parameters, not application callbacks.
-- F32 denotes IEEE binary32 operations (Rust f32); UnicodeLower denotes Rust's
-- full Unicode lowercase, which may expand one scalar into several scalars.
-- No implementation or correctness axiom for those standard dependencies is
-- asserted here. All Mimir selection, weights and accumulation are defined.
module Mimir.RetrievalRanking where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
open import Data.Char using (Char)
open import Data.Float.Base using (Float; _<ᵇ_)
open import Data.List using (List; []; _∷_; _++_; map; filterᵇ; foldl; length; take; reverse)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≟_; _≤?_; _*_; _⊔_)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text; isWhitespace)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Mimir.SourceReview using (_≟Text_)
import Mimir.CandidateGraph as Graph
import Mimir.LearningCandidates as Candidates
open import Mimir.Collections using (limitResults; validSelection) public

record F32 : Set₁ where
  field
    Value : Set
    fromNat : ℕ → Value
    decimal : ℕ → ℕ → Value -- nearest binary32 to numerator / denominator
    add divide : Value → Value → Value
    less : Value → Value → Bool -- unordered compares false

record Unicode : Set where
  field
    lowercase : Text → Text
    alphanumeric : Char → Bool

member : UUID → List UUID → Bool
member id [] = false
member id (x ∷ xs) = does (id ≟UUID x) ∨ member id xs

unique : List UUID → List UUID
unique = go []
  where
  go : List UUID → List UUID → List UUID
  go seen [] = []
  go seen (x ∷ xs) with member x seen
  ... | true = go seen xs
  ... | false = x ∷ go (x ∷ seen) xs

sameMemory : Candidates.Memory → Candidates.Memory → Bool
sameMemory a b = does (Candidates.memoryEqual a b)

visible : Maybe Text → Maybe Text → Bool
visible nothing actual = true
visible (just wanted) nothing = true
visible (just wanted) (just actual) = does (wanted ≟Text actual)

eligible : Maybe Text → List UUID → Graph.BeliefValues → Bool
eligible scope superseded b = visible scope (Graph.BeliefValues.project b) ∧
  not (sameMemory (Graph.BeliefValues.memory b) Candidates.working) ∧
  not (member (Graph.BeliefValues.identity b) superseded)

lookup : UUID → List Graph.BeliefValues → Maybe Graph.BeliefValues
lookup id [] = nothing
lookup id (b ∷ bs) with id ≟UUID Graph.BeliefValues.identity b
... | yes _ = just b
... | no _ = lookup id bs

materialize : List UUID → List Graph.BeliefValues → List Graph.BeliefValues
materialize [] all = []
materialize (id ∷ ids) all with lookup id all
... | nothing = materialize ids all
... | just b = b ∷ materialize ids all

prefix : Text → Text → Bool
prefix [] text = true
prefix (c ∷ cs) [] = false
prefix (c ∷ cs) (d ∷ ds) = does ((c ∷ []) ≟Text (d ∷ [])) ∧ prefix cs ds

contains : Text → Text → Bool
contains term [] = prefix term []
contains term text@(_ ∷ rest) = prefix term text ∨ contains term rest

-- Split on a supplied character predicate; empty pieces are discarded.
split : (Char → Bool) → Text → List Text
split separator = go []
  where
  flush : Text → List Text → List Text
  flush [] rest = rest
  flush word rest = reverse word ∷ rest
  go : Text → Text → List Text
  go word [] = flush word []
  go word (c ∷ cs) with separator c
  ... | true = flush word (go [] cs)
  ... | false = go (c ∷ word) cs

-- Insert before equals. Recursing from the right preserves original tie order.
insert : ∀ {A : Set} → (A → A → Bool) → A → List A → List A
insert before x [] = x ∷ []
insert before x (y ∷ ys) with before x y
... | true = x ∷ y ∷ ys
... | false = y ∷ insert before x ys

sort : ∀ {A : Set} → (A → A → Bool) → List A → List A
sort before [] = []
sort before (x ∷ xs) = insert before x (sort before xs)

hits : List Text → Text → ℕ
hits terms content = length (filterᵇ (λ term → contains term content) terms)

tokenBefore : (ℕ × Graph.BeliefValues) → (ℕ × Graph.BeliefValues) → Bool
tokenBefore (n , b) (m , c) with n ≟ m
... | yes _ = not (Graph.BeliefValues.probability b <ᵇ Graph.BeliefValues.probability c)
... | no _ = does (m ≤? n)

tokenRanking : Unicode → Text → List Graph.BeliefValues → List UUID
tokenRanking unicode query all = map (λ { (_ , b) → Graph.BeliefValues.identity b })
  (sort tokenBefore (filterᵇ (λ { (n , _) → not (does (n ≟ 0)) })
    (map (λ b → hits terms (Unicode.lowercase unicode (Graph.BeliefValues.content b)) , b) all)))
  where terms = split isWhitespace (Unicode.lowercase unicode query)

priorRanking : List Graph.BeliefValues → List UUID
priorRanking all = map Graph.BeliefValues.identity (sort
  (λ b c → not (Graph.BeliefValues.probability b <ᵇ Graph.BeliefValues.probability c)) all)

typeRanking : Maybe Candidates.Memory → List Graph.BeliefValues → List UUID
typeRanking nothing all = []
typeRanking (just wanted) all = map Graph.BeliefValues.identity
  (filterᵇ matching all ++ filterᵇ (λ b → not (matching b)) all)
  where matching = λ b → sameMemory wanted (Graph.BeliefValues.memory b)

cap : ∀ {A : Set} → Maybe ℕ → List A → List A
cap = limitResults

module Fusion (ops : F32) where
  open F32 ops
  Scores = List (UUID × Value)

  get : UUID → Scores → Value
  get id [] = fromNat 0
  get id ((key , value) ∷ rest) with id ≟UUID key
  ... | yes _ = value
  ... | no _ = get id rest

  credit : UUID → Value → Scores → Scores
  credit id delta [] = (id , add (fromNat 0) delta) ∷ []
  credit id delta ((key , value) ∷ rest) with id ≟UUID key
  ... | yes _ = (key , add value delta) ∷ rest
  ... | no _ = (key , value) ∷ credit id delta rest

  leg : Value → ℕ → List UUID → Scores → Scores
  leg weight rank [] scores = scores
  leg weight rank (id ∷ ids) scores = leg weight (suc rank) ids
    (credit id (divide weight (add (fromNat 60) (fromNat rank))) scores)

```

Track one identity through the nested calls. The vector list has weight one, the
token list three tenths, the prior one tenth and the preferred memory kind one half.
A missing preference contributes no entries. The cap applies after fusion so an
early cut in one list cannot by itself remove a candidate from every other list.

```agda
  scores : List UUID → List UUID → List UUID → List UUID → Scores
  scores vector token prior preferred =
    leg (decimal 5 10) 0 preferred
      (leg (decimal 1 10) 0 prior
        (leg (decimal 3 10) 0 token (leg (fromNat 1) 0 vector [])))

  rank : List UUID → List UUID → Maybe Candidates.Memory → Maybe ℕ →
    List Graph.BeliefValues → List Graph.BeliefValues
  rank vector token preferred limit matched = cap limit
    (sort (λ b c → not (less (get (Graph.BeliefValues.identity b) fused)
      (get (Graph.BeliefValues.identity c) fused))) matched)
    where fused = scores vector token (priorRanking matched) (typeRanking preferred matched)

unlimited : ∀ {A : Set} (xs : List A) → cap nothing xs ≡ xs
unlimited xs = refl

globalVisible : ∀ scope → visible scope nothing ≡ true
globalVisible nothing = refl
globalVisible (just scope) = refl
```
