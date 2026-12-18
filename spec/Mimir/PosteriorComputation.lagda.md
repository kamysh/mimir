# Which calculated belief values can be published?

Check the contributions and the result of recomputation. A failure to calculate a
new estimate cannot authorize storing an unrelated default.

If the new estimate is undefined, the previous estimate cannot
stand in for a successful calculation.

Reusing the old value preserves availability but falsely
associates it with the new evidence.

Two votes in equal proportions and two hundred votes in equal proportions can have
the same mean. A reader still needs to know how much evidence lies behind it. `mean`
uses the ratio when the total is positive and a neutral half otherwise. `confidence`
measures the excess over two units of mass on a scale that saturates at two hundred.
Saturation keeps confidence bounded at the cost of losing distinctions above that
point.

```agda
{-# OPTIONS --safe #-}
module Mimir.PosteriorComputation where

open import Data.Float.Base using (Float; _+_; _-_; _*_; _÷_; _<ᵇ_; _≤ᵇ_; isNaN)
open import Data.Bool using (Bool; true; false; _∨_; _∧_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Nullary.Decidable.Core using (_×-dec_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
import Mimir.ReviewSchema as Review
import Mimir.AssessmentScores as Scores
open import Mimir.SourceReview using (boolTrue?)

record Beta : Set where
  constructor beta
  field alpha negative : Float

clamp : Float → Float
clamp x with x <ᵇ 0.0
... | true = 0.0
... | false with 1.0 <ᵇ x
...   | true = 1.0
...   | false = x

mean : Beta → Float
mean b with 0.0 <ᵇ (Beta.alpha b + Beta.negative b)
... | true = clamp (Beta.alpha b ÷ (Beta.alpha b + Beta.negative b))
... | false = 0.5

confidence : Beta → Float
confidence b = clamp (((Beta.alpha b + Beta.negative b) - 2.0) ÷ (200.0 - 2.0))

unitInterval : Float → Bool
unitInterval value = (0.0 ≤ᵇ value) ∧ (value ≤ᵇ 1.0)

-- These are application admission rules over supplied Float operations.
-- Zero evidence is allowed; negative/nonfinite counts and an overflowing
-- total are not made valid by a clamped mean or confidence.
```

Two finite inputs can have a nonfinite sum. Checking each separately would let a
broken denominator enter the calculation. The record requires evidence about the
total as well. The later `Calculation` interface exposes the result a caller may
use. It supplies no convergence proof for an arbitrary numerical solver.

```agda
record ValidCounts (value : Beta) : Set where
  field
    finiteAlpha : Scores.finite (Beta.alpha value) ≡ true
    finiteBeta : Scores.finite (Beta.negative value) ≡ true
    finiteTotal : Scores.finite (Beta.alpha value + Beta.negative value) ≡ true
    nonnegativeAlpha : (0.0 ≤ᵇ Beta.alpha value) ≡ true
    nonnegativeBeta : (0.0 ≤ᵇ Beta.negative value) ≡ true
    validMean : unitInterval (mean value) ≡ true
    validConfidence : unitInterval (confidence value) ≡ true

validCounts? : ∀ value → Dec (ValidCounts value)
validCounts? value with boolTrue? (Scores.finite (Beta.alpha value)) ×-dec
  (boolTrue? (Scores.finite (Beta.negative value)) ×-dec
  (boolTrue? (Scores.finite (Beta.alpha value + Beta.negative value)) ×-dec
  (boolTrue? (0.0 ≤ᵇ Beta.alpha value) ×-dec
  (boolTrue? (0.0 ≤ᵇ Beta.negative value) ×-dec
  (boolTrue? (unitInterval (mean value)) ×-dec boolTrue? (unitInterval (confidence value)))))))
... | yes (a , b , total , nonnegativeA , nonnegativeB , shownMean , shownConfidence) = yes
  record { finiteAlpha = a ; finiteBeta = b ; finiteTotal = total
         ; nonnegativeAlpha = nonnegativeA ; nonnegativeBeta = nonnegativeB
         ; validMean = shownMean ; validConfidence = shownConfidence }
... | no invalid = no (λ proof → invalid
  (ValidCounts.finiteAlpha proof , ValidCounts.finiteBeta proof , ValidCounts.finiteTotal proof ,
   ValidCounts.nonnegativeAlpha proof , ValidCounts.nonnegativeBeta proof ,
   ValidCounts.validMean proof , ValidCounts.validConfidence proof))

validCounts : Beta → Bool
validCounts value = does (validCounts? value)

validCountsSound : ∀ value → validCounts value ≡ true → ValidCounts value
validCountsSound value = decisionSound (validCounts? value)
  where
  decisionSound : ∀ {A : Set} (decision : Dec A) → does decision ≡ true → A
  decisionSound (yes valid) observed = valid
  decisionSound (no invalid) ()

rejectedDecision : ∀ {A : Set} (decision : Dec A) → (A → ⊥) → does decision ≡ false
rejectedDecision (yes valid) invalid = ⊥-elim (invalid valid)
rejectedDecision (no invalid) rejected = refl

incompatible : ∀ {b} → b ≡ false → b ≡ true → ⊥
incompatible negative positive with trans (sym negative) positive
... | ()

nonfiniteAlphaRefused : ∀ value → Scores.finite (Beta.alpha value) ≡ false → validCounts value ≡ false
nonfiniteAlphaRefused value invalid = rejectedDecision (validCounts? value)
  (λ valid → incompatible invalid (ValidCounts.finiteAlpha valid))

nonfiniteBetaRefused : ∀ value → Scores.finite (Beta.negative value) ≡ false → validCounts value ≡ false
nonfiniteBetaRefused value invalid = rejectedDecision (validCounts? value)
  (λ valid → incompatible invalid (ValidCounts.finiteBeta valid))

overflowingTotalRefused : ∀ value → Scores.finite (Beta.alpha value + Beta.negative value) ≡ false → validCounts value ≡ false
overflowingTotalRefused value invalid = rejectedDecision (validCounts? value)
  (λ valid → incompatible invalid (ValidCounts.finiteTotal valid))

negativeAlphaRefused : ∀ value → (0.0 ≤ᵇ Beta.alpha value) ≡ false → validCounts value ≡ false
negativeAlphaRefused value invalid = rejectedDecision (validCounts? value)
  (λ valid → incompatible invalid (ValidCounts.nonnegativeAlpha valid))

negativeBetaRefused : ∀ value → (0.0 ≤ᵇ Beta.negative value) ≡ false → validCounts value ≡ false
negativeBetaRefused value invalid = rejectedDecision (validCounts? value)
  (λ valid → incompatible invalid (ValidCounts.nonnegativeBeta valid))

-- This includes empty evidence. It states the application's neutral branch
-- for arbitrary counts, without proving the external Float implementation.
nonpositiveTotalIsNeutral : ∀ value → (0.0 <ᵇ (Beta.alpha value + Beta.negative value)) ≡ false → mean value ≡ 0.5
nonpositiveTotalIsNeutral value nonpositive rewrite nonpositive = refl

prior : Float → Float → Beta
prior probability certainty = beta (probability * strength) ((1.0 - probability) * strength)
  where strength = 2.0 + certainty * (200.0 - 2.0)

maximum : Float → Float → Float
maximum a b with isNaN a | isNaN b
... | true | _ = b
... | false | true = a
... | false | false with a <ᵇ b
...   | true = b
...   | false = a

record Node : Set where
  constructor node
  field identity : UUID; fixed original : Beta

record Edge : Set where
  constructor edge
  field source target : UUID; relation : Review.Relation; weight : Float

State = List (UUID × Beta)
External = List (UUID × Float)
Seed = Maybe (UUID × Float)

validState : State → Bool
validState [] = true
validState ((_ , value) ∷ rest) = validCounts value ∧ validState rest

andLeft : ∀ a b → a ∧ b ≡ true → a ≡ true
andLeft false b ()
andLeft true b observed = refl

andRight : ∀ a b → a ∧ b ≡ true → b ≡ true
andRight false b ()
andRight true b observed = observed

ValidState : State → Set
ValidState = All (λ { (_ , value) → ValidCounts value })

validStateSound : ∀ values → validState values ≡ true → ValidState values
validStateSound [] observed = []
validStateSound ((_ , value) ∷ rest) observed =
  validCountsSound value (andLeft (validCounts value) (validState rest) observed) ∷
  validStateSound rest (andRight (validCounts value) (validState rest) observed)

validNodes : List Node → Bool
validNodes [] = true
validNodes (value ∷ rest) = validCounts (Node.fixed value) ∧
  validCounts (Node.original value) ∧ validNodes rest

validEdges : List Edge → Bool
validEdges [] = true
validEdges (value ∷ rest) = unitInterval (Edge.weight value) ∧ validEdges rest

referenced : UUID → List Edge → Bool
referenced id [] = false
referenced id (edgeRow ∷ rest) with id ≟UUID Edge.source edgeRow
... | yes same = true
... | no different = referenced id rest

-- An unrelated row in another project is not an inference input merely
-- because it is present in the supplied lookup table.
validExternal : List Edge → External → Bool
validExternal edges [] = true
validExternal edges ((id , value) ∷ rest) with referenced id edges
... | false = validExternal edges rest
... | true = unitInterval value ∧ validExternal edges rest

validSeed : Seed → Bool
validSeed nothing = true
validSeed (just (_ , value)) = unitInterval value

lookup : ∀ {A : Set} → UUID → List (UUID × A) → Maybe A
lookup id [] = nothing
lookup id ((key , value) ∷ rest) with id ≟UUID key
... | yes same = just value
... | no different = lookup id rest

record Result : Set where
  constructor result
  field writes : State; numericFailure : Bool


```

## How propagation ends

For a parent at probability one half, an edge of weight one adds two
units to its child's prior. Support and cause increase the positive count,
defeat increases the negative count and contradiction adds nothing. A seed
keeps its given probability. Missing parents contribute nothing. The caller
selects surgical edges before computing an intervention.

Each sweep starts each child's sum at its fixed prior and reads the latest
parent values in the supplied order. Reusing the previous sum would count
evidence twice. Compare both counts with the previous sweep, then with the
stored pair for publication. A tolerance could silently discard a change
in confidence. A repeated moving state instead fails with no writes.

`iteratePairs` doubles the number of available sweeps per bit. There are
at most 128 bits per pair and the node order never changes. One extra
doubling covers the return to a visited state even for an empty graph.
This structural bound makes recursion total without a tunable pass limit.
The empty calculation record keeps existing callers uniform and exposes
no solver choice.

```agda
open import Data.Float.Base using (_≡ᵇ_)
import Data.Nat as Nat
import Data.List as L
import Data.Bool.ListAction as Action
open import Data.Product using (proj₁; proj₂)
open import Agda.Builtin.Float using (primFloatToWord64)
open import Agda.Builtin.Word using (primWord64ToNat)

equalPair : Beta → Beta → Bool
equalPair (beta a b) (beta c d) = (a ≡ᵇ c) ∧ (b ≡ᵇ d)

bits : Float → ℕ
bits x with primFloatToWord64 x
... | nothing = zero
... | just word = suc (primWord64ToNat word)

sameBits : Beta → Beta → Bool
sameBits (beta a b) (beta c d) = (bits a Nat.≡ᵇ bits c) ∧ (bits b Nat.≡ᵇ bits d)

sameState : (Beta → Beta → Bool) → State → State → Bool
sameState eq [] [] = true
sameState eq ((_ , a) ∷ xs) ((_ , b) ∷ ys) = eq a b ∧ sameState eq xs ys
sameState eq _ _ = false

parent : Seed → External → State → UUID → Maybe Float
parent (just (key , v)) ext st id with key ≟UUID id
... | yes _ = just v
... | no _ = parent nothing ext st id
parent nothing ext st id with lookup id st
... | just b = just (mean b)
... | nothing = lookup id ext

add : Review.Relation → Float → Beta → Beta
add Review.contradicts d b = b
add Review.defeats d (beta a b) = beta a (b + d)
add _ d (beta a b) = beta (a + d) b

module Solver (seed : Seed) (ext : External) (edges : List Edge) (nodes : List Node) where
  unpinned : Seed → UUID → Bool
  unpinned nothing _ = true
  unpinned (just (key , _)) id = not (does (id ≟UUID key))

  active : UUID → Bool
  active = unpinned seed

  contribute : UUID → State → Beta → Edge → Beta
  contribute id st b (edge src dst kind weight) with dst ≟UUID id | parent seed ext st src
  ... | yes _ | just p = add kind ((weight * p) * 4.0) b
  ... | _ | _ = b

  update : State → Node → State
  update st (node id prior₀ _) with active id
  ... | false = st
  ... | true = map replace st
    where
    replace : UUID × Beta → UUID × Beta
    replace (key , b) with key ≟UUID id
    ... | yes _ = key , L.foldl (contribute id st) prior₀ edges
    ... | no _ = key , b

  changed : State → Node → State
  changed st (node id _ old) with active id | lookup id st
  ... | true | just b = ifChanged b
    where
    ifChanged : Beta → State
    ifChanged v with equalPair v old
    ... | true = []
    ... | false = (id , v) ∷ []
  ... | _ | _ = []

  data Progress : Set where
    moving : State → List State → Progress
    stopped : Result → Progress

  failed : Progress
  failed = stopped (result [] true)

  advance : Progress → Progress
  advance (stopped r) = stopped r
  advance (moving st seen) with Action.any (sameState sameBits st) seen
  ... | true = failed
  ... | false with L.foldl update st nodes
  ...   | next with validState next | sameState equalPair st next
  ...     | false | _ = failed
  ...     | true | true = stopped (result (L.concatMap (changed next) nodes) false)
  ...     | true | false = moving next (st ∷ seen)

  iteratePairs : ℕ → Progress → Progress
  iteratePairs _ (stopped r) = stopped r
  iteratePairs zero p@(moving _ _) = advance p
  iteratePairs (suc n) p@(moving _ _) = iteratePairs n (iteratePairs n p)

  solve : Result
  solve with iteratePairs (suc (128 Nat.* L.length nodes))
    (moving (map (λ n → Node.identity n , Node.fixed n) nodes) [])
  ... | stopped r = r
  ... | moving _ _ = result [] true

record Calculation : Set where
  constructor propagation
  calculate : Bool → Seed → External → List Edge → List Node → Result
  calculate _ = Solver.solve
```
