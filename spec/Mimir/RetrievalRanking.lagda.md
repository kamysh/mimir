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
module Mimir.RetrievalRanking where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
open import Data.Char using (Char)
open import Data.Float.Base using (Float; fromℕ; _+_; _÷_; _<ᵇ_)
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

```

## Who decides whether a query has terms?

A case conversion cannot erase a word. Mimir uses standard lowercase
conversion. For ASCII, mapping each scalar suffices. Outside ASCII
a lowercase mapping can expand a character or depend on the surrounding
word, so a one-character table would lose information. Keep that whole
word operation and Unicode property lookup in the trusted library.
A nonempty word has a first output character. The application chooses
the separators, the match rule and the score. For example an underscore
splits pattern terms, while a space separates belief query words.

```agda
import Agda.Builtin.Char as Scalar
import Data.Bool.ListAction as Characters

record Unicode : Set where
  field
    fullLowercase : Char → Text → Char × Text
    unicodeAlphanumeric : Char → Bool

  lowercase : Text → Text
  lowercase [] = []
  lowercase word@(c ∷ cs) with Characters.all Scalar.primIsAscii word
  ... | true = map Scalar.primToLower word
  ... | false with fullLowercase c cs
  ...   | first , rest = first ∷ rest

  alphanumeric : Char → Bool
  alphanumeric c with Scalar.primIsAscii c
  ... | true = Scalar.primIsAlpha c ∨ Scalar.primIsDigit c
  ... | false = unicodeAlphanumeric c

member : UUID → List UUID → Bool
member id [] = false
member id (x ∷ xs) = does (id ≟UUID x) ∨ member id xs

-- Expose the accumulator so callers can prove preservation of distinct
-- identifiers across the whole recursion, including a nonempty prefix.
uniqueFrom : List UUID → List UUID → List UUID
uniqueFrom seen [] = []
uniqueFrom seen (x ∷ xs) with member x seen
... | true = uniqueFrom seen xs
... | false = x ∷ uniqueFrom (x ∷ seen) xs

unique : List UUID → List UUID
unique = uniqueFrom []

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

```

## How much precision does a place in the list need?

PostgreSQL compares embeddings whose components use binary32. Once it has
returned the ordered identities, fusion uses their positions. It never adds
the components or the distances to the scores. We can therefore keep the
stored vectors and change how we add up credit for each belief.

Consider two beliefs with zero-based positions (3, 27, 8) and (4, 16, 22)
in the vector, token and prior lists. With no type preference, binary32
rounds both accumulated scores to the same value. Binary64 gives about
0.02079187997 and 0.02079188062. The second belief wins even if it came
later in the input. At a page boundary this can change which belief appears.

A binary32 accumulator saves four bytes per score. We choose binary64 to
resolve close scores and to give every caller the same arithmetic through
Agda’s standard `Float`. An abstract record of operations would let callers
supply a different comparison or rounding rule. The remaining `Unicode`
parameter controls how text is interpreted before scoring.

`leg` converts each position with `fromℕ`, adds 60, then divides the weight
by that sum. `credit` adds this contribution to the running score, starting
at zero. Each operation rounds separately. Changing the order of additions
can change the last bits even with the wider representation.

```agda
module Fusion where
  Scores = List (UUID × Float)

  get : UUID → Scores → Float
  get id [] = 0.0
  get id ((key , value) ∷ rest) with id ≟UUID key
  ... | yes _ = value
  ... | no _ = get id rest

  credit : UUID → Float → Scores → Scores
  credit id delta [] = (id , 0.0 + delta) ∷ []
  credit id delta ((key , value) ∷ rest) with id ≟UUID key
  ... | yes _ = (key , value + delta) ∷ rest
  ... | no _ = (key , value) ∷ credit id delta rest

  leg : Float → ℕ → List UUID → Scores → Scores
  leg weight rank [] scores = scores
  leg weight rank (id ∷ ids) scores = leg weight (suc rank) ids
    (credit id (weight ÷ (60.0 + fromℕ rank)) scores)

```

Track one identity through the nested calls. The vector list has weight one, the
token list three tenths, the prior one tenth and the preferred memory kind one half.
A missing preference contributes no entries. The cap applies after fusion so an
early cut in one list cannot by itself remove a candidate from every other list.
For equal scores the comparison permits the earlier input to come first.
The right-to-left insertion sort preserves that order before the cut.

```agda
  scores : List UUID → List UUID → List UUID → List UUID → Scores
  scores vector token prior preferred =
    leg 0.5 0 preferred
      (leg 0.1 0 prior
        (leg 0.3 0 token (leg 1.0 0 vector [])))

  rank : List UUID → List UUID → Maybe Candidates.Memory → Maybe ℕ →
    List Graph.BeliefValues → List Graph.BeliefValues
  rank vector token preferred limit matched = cap limit
    (sort (λ b c → not (get (Graph.BeliefValues.identity b) fused <ᵇ
      get (Graph.BeliefValues.identity c) fused)) matched)
    where fused = scores vector token (priorRanking matched) (typeRanking preferred matched)

unlimited : ∀ {A : Set} (xs : List A) → cap nothing xs ≡ xs
unlimited xs = refl

globalVisible : ∀ scope → visible scope nothing ≡ true
globalVisible nothing = refl
globalVisible (just scope) = refl
```
