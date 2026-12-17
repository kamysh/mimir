# Which beliefs may an observation change?

Restrict changes to eligible targets. Reading a shared claim for context does not
itself give a project review permission to rewrite it.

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
-- Project observations may update only durable beliefs in that exact project.
-- Global beliefs are readable context, but are not implicit learning targets.
module Mimir.LearningTargets where

open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; just; nothing)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)
open import Mimir.LearningCandidates using (Memory; Persistent; checkPersistent)
open import Mimir.Validation

record Belief : Set where
  constructor belief
  field identity : UUID; project : Maybe Text; memory : Memory

lookup : UUID → List Belief → Maybe Belief
lookup id [] = nothing
lookup id (b ∷ rest) with id ≟UUID Belief.identity b
... | yes _ = just b
... | no _ = lookup id rest

ExactProject : Text → Maybe Text → Set
ExactProject project nothing = ⊥
ExactProject project (just actual) = actual ≡ project

checkProject : ∀ project actual → Checked (ExactProject project actual)
checkProject project nothing = rejected
  (fault [] wrongIdentity "global belief is not a project learning target") (λ p → p)
checkProject project (just actual) = check
  (fault [] wrongIdentity "belief must belong to the experience project") (actual ≟Text project)

Allowed : Text → Maybe Belief → Set
Allowed project nothing = ⊥
Allowed project (just b) = ExactProject project (Belief.project b) × Persistent (Belief.memory b)

checkAllowed : ∀ project found → Checked (Allowed project found)
checkAllowed project nothing = rejected (fault [] missingReference "belief was not found") (λ p → p)
checkAllowed project (just b) = combine (checkProject project (Belief.project b)) (checkPersistent (Belief.memory b))

Valid : Text → List Belief → List UUID → Set
Valid project beliefs = All (λ id → Allowed project (lookup id beliefs))

validate : ∀ project beliefs ids → Checked (Valid project beliefs ids)
validate project beliefs = allChecked (λ id → checkAllowed project (lookup id beliefs))

globalCannotBeChanged : ∀ project id memory → Allowed project (just (belief id nothing memory)) → ⊥
globalCannotBeChanged project id memory (impossible , persistent) = impossible

missingCannotBeChanged : ∀ project → Allowed project nothing → ⊥
missingCannotBeChanged project proof = proof

validTargetsNeverRejected : ∀ project beliefs ids → Valid project beliefs ids →
  reported (validate project beliefs ids) ≡ []
validTargetsNeverRejected project beliefs ids = noFalseRejection (validate project beliefs ids)
```
