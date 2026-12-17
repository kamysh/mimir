# Which saved assessment answers a lookup?

Read assessments through the stored review they describe. A lookup for an old
revision must not acquire a newer judgment through a shared lesson key.

An assessment belongs to an identified lesson, observation revision, scope and
evaluation rule. Keep earlier judgments for audit. Compute the current view from
eligible contributions and distinguish measured outcomes from unresolved reports.

**Example.** An agent says a workaround succeeded. A later tool result shows it
failed. History explains both records. The current assessment must not award a
success merely because the earlier report sounded confident.

**Tradeoffs.** Keeping only the latest score is quick to read but hides why it
changed. Retaining the contributing judgments costs space and allows a disputed
score to be checked.

## Formal specification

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
