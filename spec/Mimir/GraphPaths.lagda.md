# Which beliefs are reachable along a path?

Follow paths across allowed edge kinds. A chain can cross from support to
disagreement. Limiting traversal to the first kind drops affected beliefs.

Preserve the identities and direction of the participating beliefs. A supporting
observation, a cause, a defeat and a contradiction make different claims. Check
both endpoints before changing the graph. Deleting a node removes its attached
relations and preserves unrelated nodes. Reads describe the visible records under
their documented snapshot rules.

**Example.** A cause links a service outage to an alarm. Following the alarm
backwards as a cause of the outage would reverse the claim. A contradiction, by
contrast, should be visible from either side.

**Tradeoffs.** One undirected link type is easy to search but loses the difference
between explanation and disagreement. Keeping relation types requires more checks
and permits meaningful traversal.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Required results are specified by reachability, without reimplementing the
-- AGE engine. NativeQuery records current SQL choices separately; those choices
-- must not weaken the existing mixed-edge closure requirement in Graph.lagda.md.
module Mimir.GraphPaths where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Unit using (⊤)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Mimir.Text using (Text)
open import Mimir.UUIDGroups using (UUID)
import Mimir.CandidateGraph as G
import Mimir.CandidateRegistry as Registry
import Mimir.ReviewEdges as E
import Mimir.ReviewSchema as Review
import Mimir.RetrievalRanking as R

Live : List G.BeliefValues → UUID → Set
Live beliefs id = Σ G.BeliefValues (λ b → b ∈ beliefs × G.BeliefValues.identity b ≡ id)

data Mode : Set where propagation causalOnly : Mode

Carries : Mode → Review.Relation → Set
Carries propagation Review.supports = ⊤
Carries propagation Review.defeats = ⊤
Carries propagation Review.causes = ⊤
Carries causalOnly Review.causes = ⊤
Carries _ _ = ⊥

record Hop (mode : Mode) (beliefs : List G.BeliefValues) (edges : List E.Edge) (source target : UUID) : Set where
  constructor hop
  field
    selected : E.Edge
    present : selected ∈ edges
    sourceMatches : E.Edge.from selected ≡ source
    targetMatches : E.Edge.to selected ≡ target
    carries : Carries mode (E.Edge.relation selected)
    sourceLive : Live beliefs source
    targetLive : Live beliefs target

data Reaches (mode : Mode) (beliefs : List G.BeliefValues) (edges : List E.Edge) : UUID → UUID → Set where
  one : ∀ {source target} → Hop mode beliefs edges source target → Reaches mode beliefs edges source target
  more : ∀ {source middle target} → Hop mode beliefs edges source middle →
    Reaches mode beliefs edges middle target → Reaches mode beliefs edges source target

data Query : Set where
  allDownstream causalDownstream : UUID → Query
  directScoped : UUID → Text → Query

Eligible : Query → List G.BeliefValues → List E.Edge → G.BeliefValues → Set
Eligible (allDownstream seed) beliefs edges b = b ∈ beliefs × Reaches propagation beliefs edges seed (G.BeliefValues.identity b)
Eligible (causalDownstream seed) beliefs edges b = b ∈ beliefs × Reaches causalOnly beliefs edges seed (G.BeliefValues.identity b)
Eligible (directScoped seed project) beliefs edges b = b ∈ beliefs ×
  (Hop propagation beliefs edges seed (G.BeliefValues.identity b) × R.visible (just project) (G.BeliefValues.project b) ≡ true)

-- There is no ORDER BY here: any order of the complete distinct result set is
-- permitted. Missing reachable beliefs and foreign additions are forbidden.
record Returned (query : Query) (beliefs : List G.BeliefValues) (edges : List E.Edge) (rows : List G.BeliefValues) : Set where
  field
    sound : All (Eligible query beliefs edges) rows
    complete : ∀ b → Eligible query beliefs edges b → b ∈ rows
    unique : Registry.IDs.Unique (map G.BeliefValues.identity rows)
```
