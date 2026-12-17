# What makes a review new, repeated or stale?

Separate refusal, an exact repeat and a fresh change. Repeating a successful
submission after losing its reply must not create a second independent vote.

A decision applies to one version of an observation. Validate scope, targets and
previous decision before changing shared knowledge. Replace the old contribution
as a unit. Keep history for explanation. An exact replay returns the existing
result without adding a second contribution.

**Example.** Two reviewers start with the same revision. One saves a correction.
The second must see that change before replacing it. Resending the first identical
request after a lost response must not multiply its influence.

**Tradeoffs.** Appending every decision is easy to audit but leaves superseded
conclusions active. Tracking which revision contributes requires more bookkeeping
and permits corrections to undo earlier effects.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Classify the existing revision-checking function before journal effects are
-- chosen. A replay and a fresh review must not share an append-history branch.
module Mimir.ReviewPlan where

open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; _≟_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)
import Mimir.LearningContracts as Contracts

module Over (Payload : Set) (equal : DecidableEquality Payload) where
  module R = Contracts.Revision Payload equal

  data Plan (before : R.Cell) (payload : Payload) : Maybe R.Cell → Set where
    refused : Plan before payload nothing
    replayed : Plan before payload (just before)
    fresh : Plan before payload (just (R.commit before payload))

  classify : ∀ before owner source expected payload valid →
    Plan before payload (R.submit before owner source expected payload valid)
  classify before owner source expected payload valid
    with owner ≟Text R.Cell.project before | source ≟ R.Cell.current before
  ... | no _ | _ = refused
  ... | yes _ | no _ = refused
  ... | yes _ | yes _ with R.replay before expected payload
  ...   | true = replayed
  ...   | false with expected ≟ R.Cell.review before | valid
  ...     | no _ | _ = refused
  ...     | yes _ | false = refused
  ...     | yes _ | true = fresh

  -- The plan type itself prevents a confirmed exact replay from being
  -- reclassified as a new journal entry with a higher review revision.
  data IsReplay {before payload} : ∀ {after} → Plan before payload after → Set where
    isReplay : IsReplay replayed

  unchangedMeansReplay : ∀ before payload {after} (plan : Plan before payload after) →
    after ≡ just before → IsReplay plan
  unchangedMeansReplay before payload refused ()
  unchangedMeansReplay before payload replayed same = isReplay
  unchangedMeansReplay before payload fresh same = ⊥-elim
    (Contracts.not-successor (R.Cell.review before)
     (sym (cong R.Cell.review (just-injective same))))
```
