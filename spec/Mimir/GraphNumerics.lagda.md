# Which probabilities may enter a relationship?

Preserve the operation order used to produce a reported probability. Rearranging
an ideal formula can change a rounded result at a selection threshold.

Two ways to group three rounded factors may produce different last
digits in an edge probability.

Reordering can save operations but makes a stored result harder
to reproduce.

A contradiction can outlive one of the beliefs it names. `activeContradictions`
looks up both endpoints and skips an incomplete pair. Assigning a missing endpoint
probability zero would manufacture an observation about a belief the reader never
saw.

```agda
{-# OPTIONS --safe #-}
-- Current public graph numerics. Legacy ideal-rational Beta laws remain in
-- Beta.lagda.md; this module fixes the application's finite operation order.
module Mimir.GraphNumerics where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
open import Data.Float.Base using (Float; fromℤ; _+_; _-_; _*_; _÷_; _**_; _<ᵇ_; _≤ᵇ_)
open import Data.Integer using (ℤ)
import Data.Integer as Int
open import Data.Integer.DivMod using (_/ℕ_)
open import Data.List using (List; []; _∷_; map; filterᵇ)
open import Data.Maybe using (Maybe; just; nothing)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Mimir.CandidateGraph as Graph
import Mimir.LearningCandidates as Candidates
import Mimir.RetrievalRanking as Ranking
import Mimir.PosteriorComputation as P
import Mimir.AssessmentScores as Scores
import Mimir.ReviewSchema as Review
import Mimir.EvidenceValidity as Evidence

probability : Float → Bool
probability x = (0.0 ≤ᵇ x) ∧ (x ≤ᵇ 1.0)

activeContradictions : List Graph.BeliefValues → List (UUID × UUID) → List (UUID × UUID)
activeContradictions beliefs [] = []
activeContradictions beliefs ((a , b) ∷ pairs) with Ranking.lookup a beliefs | Ranking.lookup b beliefs
... | just first | just second with 1.0 <ᵇ
  (Graph.BeliefValues.probability first + Graph.BeliefValues.probability second)
...   | true = (a , b) ∷ activeContradictions beliefs pairs
...   | false = activeContradictions beliefs pairs
activeContradictions beliefs ((a , b) ∷ pairs) | nothing | _ = activeContradictions beliefs pairs
activeContradictions beliefs ((a , b) ∷ pairs) | just first | nothing = activeContradictions beliefs pairs

-- Timestamps are signed UTC nanoseconds. Whole elapsed seconds are used,
-- matching chrono; negative elapsed durations are clamped to zero days.
decayed : ℤ → Float → Float → Graph.BeliefValues → P.Beta
decayed now factor mass belief = P.beta
  (1.0 + retention * (Graph.BeliefValues.alpha belief - 1.0))
  (1.0 + retention * (Graph.BeliefValues.beta belief - 1.0))
  where
  days = P.maximum (fromℤ ((now Int.- Graph.BeliefValues.activated belief) /ℕ 1000000000) ÷ 86400.0) 0.0
  base = factor ** days
  retention = 1.0 - ((1.0 - base) ÷ (1.0 + mass))

decayChanged : Graph.BeliefValues → P.Beta → Bool
decayChanged b value =
  (threshold <ᵇ Scores.absolute (P.Beta.alpha value - Graph.BeliefValues.alpha b)) ∨
  (threshold <ᵇ Scores.absolute (P.Beta.negative value - Graph.BeliefValues.beta b))
  where
  threshold = 0.0000000000000002220446049250313 *
    P.maximum (Graph.BeliefValues.alpha b + Graph.BeliefValues.beta b) 1.0

massOf : UUID → List (UUID × Float) → Float
massOf id masses with P.lookup id masses
... | nothing = 0.0
... | just mass = mass

decayRows : ℤ → Float → List (UUID × Float) → List Graph.BeliefValues → Maybe P.State
decayRows now factor masses [] = just []
decayRows now factor masses (b ∷ bs) with Graph.BeliefValues.memory b
... | Candidates.experiential = decayRows now factor masses bs
... | Candidates.working = decayRows now factor masses bs
... | Candidates.fact with Evidence.validBelief b ∧
  Scores.finite (massOf (Graph.BeliefValues.identity b) masses) ∧
  (0.0 ≤ᵇ massOf (Graph.BeliefValues.identity b) masses) ∧
  P.validCounts (decayed now factor (massOf (Graph.BeliefValues.identity b) masses) b)
...   | false = nothing
...   | true with decayChanged b (decayed now factor (massOf (Graph.BeliefValues.identity b) masses) b)
...     | false = decayRows now factor masses bs
...     | true with decayRows now factor masses bs
...       | nothing = nothing
...       | just rest = just ((Graph.BeliefValues.identity b , decayed now factor (massOf (Graph.BeliefValues.identity b) masses) b) ∷ rest)

decay : ℤ → Float → List (UUID × Float) → List Graph.BeliefValues → Maybe P.State
decay now factor masses beliefs with probability factor
... | false = nothing
... | true = decayRows now factor masses beliefs

-- The store supplies each link timestamp, using the epoch for legacy links.
-- HashMap iteration order is intentionally not invented: callers provide the
-- enumeration order, and duplicate target identities are removed before use.
record Defeat : Set where
  constructor defeat
  field source target : UUID; recordedAt : ℤ

latest : UUID → List Defeat → Maybe ℤ
latest id [] = nothing
latest id (e ∷ es) with id ≟UUID Defeat.target e
... | no _ = latest id es
... | yes _ with latest id es
...   | nothing = just (Defeat.recordedAt e)
...   | just time = just (Defeat.recordedAt e Int.⊔ time)

expired : ℤ → ℤ → Float → List Graph.BeliefValues → List Defeat → UUID → Bool
expired now grace threshold beliefs edges id with Ranking.lookup id beliefs | latest id edges
... | just belief | just time = not (threshold ≤ᵇ Graph.BeliefValues.probability belief) ∧
  does (grace Int.≤? (now Int.- time))
... | _ | _ = false

```

A sweep needs both a numerical test and a time reference. The latest defeat sets the
clock for its target. Using the oldest defeat would let an old event consume the
grace period for a new one. The memory exemptions below let readers check exactly
which rows the decay policy leaves alone.

```agda
expiredTargets : ℤ → ℤ → Float → List Graph.BeliefValues → List Defeat → List UUID → List UUID
expiredTargets now grace threshold beliefs edges enumeration =
  filterᵇ (expired now grace threshold beliefs edges) (Ranking.unique enumeration)

surgical : UUID → P.Edge → Bool
surgical target incoming = not (does (target ≟UUID P.Edge.target incoming)) ∧ causes (P.Edge.relation incoming)
  where
  causes : Review.Relation → Bool
  causes Review.causes = true
  causes _ = false

project : P.State → List (UUID × Float)
project = map (λ { (id , b) → id , P.mean b })

workingExempt : ∀ now factor masses b bs → Graph.BeliefValues.memory b ≡ Candidates.working →
  decayRows now factor masses (b ∷ bs) ≡ decayRows now factor masses bs
workingExempt now factor masses b bs same rewrite same = refl

experientialExempt : ∀ now factor masses b bs → Graph.BeliefValues.memory b ≡ Candidates.experiential →
  decayRows now factor masses (b ∷ bs) ≡ decayRows now factor masses bs
experientialExempt now factor masses b bs same rewrite same = refl
```
