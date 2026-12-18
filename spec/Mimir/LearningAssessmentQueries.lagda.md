# Which saved assessment answers a lookup?

Read assessments through the stored review they describe. A lookup for an old
revision must not acquire a newer judgment through a shared lesson key.

Two rubrics score the same belief. Return the requested rubric and
scope.

Combining them gives a larger sample at the cost of mixing
different questions.

A score answers “what contributes now?” History answers “what did we know then?”
Reusing the current filter for both would erase the explanation for an earlier
decision. `view` locates their shared data. The definitions of `scores` and
`history` show where the queries diverge. Neither route creates an assessment.

```agda
{-# OPTIONS --safe #-}
-- Bind assessment reads to actual stored review timestamps and graph targets.
module Mimir.LearningAssessmentQueries where

open import Data.List using (map)
open import Data.Nat using (ℕ)
open import Data.Maybe using (Maybe)
import Mimir.LearningStore as Store
import Mimir.ReviewPreparationPublication as Publication
import Mimir.AssessmentRead as Read
import Mimir.AssessmentSelection as Selection
import Mimir.LearningRecompute as Recompute

view : Store.World → Read.World
view w = Read.world (Publication.World.ledger (Store.World.publication w))
  (Publication.World.assessments (Store.World.publication w))
  (λ id revision → Store.timestamp id revision (Store.World.reviewTimes w))

scores : Selection.Query → Store.World → Read.ScoreResult
scores q w = Read.getAssessment q
  (map Recompute.target (Recompute.beliefs (Publication.World.nodes (Store.World.publication w)))) (view w)

history : Selection.Query → Store.World → ℕ → Maybe ℕ → Read.HistoryResult
history q w offset limit = Read.history q (view w) offset limit
```
