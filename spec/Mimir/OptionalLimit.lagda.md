# How is an omitted retention limit interpreted?

Absence of a cap allows any size. A configured zero allows only an empty value.
Conflating these would retain information the operator chose to exclude.

Identify the failing operation and retain enough information for diagnosis under
the configured retention policy. Distinguish a missing limit from a zero limit.
Keep local operational information separate from durable task data. Respect the
rejection rule for invalid replies.

**Example.** If an old log entry is removed to honor a size limit, its unresolved
review must still appear as pending. If the logger cannot start, report that
condition without claiming the review itself failed.

**Tradeoffs.** Keeping everything forever helps investigation but consumes
unbounded disk space. Bounded operational history can lose old detail and protects
the records needed to continue work.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Storage caps apply to retained diagnostics, never complete task state.
module Mimir.OptionalLimit where
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≤_; _≤?_)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (Dec; yes)
Within : Maybe ℕ → ℕ → Set
Within nothing size = ⊤
Within (just maximum) size = size ≤ maximum
check : ∀ limit size → Dec (Within limit size)
check nothing size = yes tt
check (just maximum) size = size ≤? maximum
```
