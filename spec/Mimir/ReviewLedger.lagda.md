# Which request produced the applied decision?

Distinguish what was requested from what was applied. Fresh identifiers assigned
during publication must remain available when an identical request is repeated.

A candidate called sample receives a stored ID. Retrying the original request still uses sample.

Comparing only the materialized row would reject an identical retry. Recording the request alongside its applied result costs storage but preserves idempotence.

The cell answers which review currently applies. The history answers which versions
were recorded. A corrected source can have a nonempty history and no applicable
assessment. Treating the most recent historical payload as automatically active
would restore the very conclusion the correction withdrew.

```agda
{-# OPTIONS --safe #-}
-- Typed requested/applied review rows. Retry comparison uses the submitted
-- request key, while active effects use the stored applied review. No global
-- request-to-effects function is assumed: each append receives the result of
-- the state-dependent preparation. ReviewWriteSet connects that preparation.
module Mimir.ReviewLedger where

import Data.Empty
open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; subst; sym)
open import Mimir.ReviewSchema using (Review)
open import Mimir.SemanticKey using (Key; equal)
import Mimir.LearningKeys as Keys
import Mimir.LearningContracts as Contracts
import Mimir.ReviewJournal as Journal

module J = Journal.Over Key Key equal (λ key → key)
module R = J.R

record Version : Set where
  constructor version
  field
    source revision : ℕ
    requested applied : Review

requestEntry : Version → J.Entry
requestEntry row = J.version (Version.source row) (Version.revision row)
  (Keys.review (Version.requested row)) (Keys.review (Version.requested row))

head : List Version → Maybe Version
head [] = nothing
head (row ∷ rest) = just row

-- A live request pointer must refer to precisely the newest row, at the same
-- source/review revisions. Stale histories may remain after source correction.
Matches : R.Cell → Maybe Key → Maybe Version → Set
Matches state nothing row = ⊤
Matches state (just key) nothing = Data.Empty.⊥
Matches state (just key) (just row) = key ≡ Keys.review (Version.requested row) ×
  (R.Cell.current state ≡ Version.source row × R.Cell.review state ≡ Version.revision row)

record World : Set where
  constructor world
  field
    cells : UUID → R.Cell
    histories : UUID → List Version

module Cells = Contracts.OwnershipWith UUID R.Cell _≟UUID_
module Histories = Contracts.OwnershipWith UUID (List Version) _≟UUID_

ConsistentAt : World → UUID → Set
ConsistentAt before identity =
  J.Ordered (R.Cell.review (World.cells before identity)) (map requestEntry (World.histories before identity)) ×
  Matches (World.cells before identity) (R.Cell.contribution (World.cells before identity))
    (head (World.histories before identity))

Consistent : World → Set
Consistent before = ∀ identity → ConsistentAt before identity

next : UUID → World → Review → Review → Version
next identity before requested applied = version
  (R.Cell.current (World.cells before identity)) (suc (R.Cell.review (World.cells before identity))) requested applied

append : UUID → World → Review → Review → World
append identity before requested applied = world
  (Cells.write identity (R.commit (World.cells before identity) (Keys.review requested)) (World.cells before))
  (Histories.write identity (next identity before requested applied ∷ World.histories before identity) (World.histories before))

```

Appending a version has two obligations. The new head must agree with the new cell,
and earlier entries must remain accessible. Follow the identity comparison in the
proof to see why changing one experience preserves the agreement for all other
experiences.

```agda
appendConsistent : ∀ identity before requested applied → Consistent before → Consistent (append identity before requested applied)
appendConsistent identity before requested applied consistent queried with queried ≟UUID identity
... | yes refl = J.newest refl (proj₁ (consistent identity)) , refl , refl , refl
... | no different = consistent queried

installedHistory : ∀ identity before requested applied →
  World.histories (append identity before requested applied) identity ≡
    next identity before requested applied ∷ World.histories before identity
installedHistory identity before requested applied = Histories.write-own identity
  (next identity before requested applied ∷
   World.histories before identity)
  (World.histories before)

historyRetained : ∀ identity before requested applied row → row ∈ World.histories before identity →
  row ∈ World.histories (append identity before requested applied) identity
historyRetained identity before requested applied row member = subst (λ rows → row ∈ rows)
  (sym (installedHistory identity before requested applied))
  (there member)

unrelatedUnchanged : ∀ identity before requested applied other → other ≢ identity →
  World.cells (append identity before requested applied) other ≡ World.cells before other ×
  World.histories (append identity before requested applied) other ≡ World.histories before other
unrelatedUnchanged identity before requested applied other different = Cells.write-other identity other
  (R.commit (World.cells before identity) (Keys.review requested))
  (World.cells before) different
  ,
  Histories.write-other identity other
  (next identity before requested applied ∷
   World.histories before identity)
  (World.histories before) different

-- Correction retracts the live request pointer and preserves every immutable
-- requested/applied row. Active effects must follow this pointer, not history
-- presence alone.
correct : UUID → World → World
correct identity before = world
  (Cells.write identity (R.correct (World.cells before identity)) (World.cells before)) (World.histories before)

correctionConsistent : ∀ identity before → Consistent before → Consistent (correct identity before)
correctionConsistent identity before consistent queried with queried ≟UUID identity
... | yes refl = proj₁ (consistent identity) , tt
... | no different = consistent queried

activeApplied : R.Cell → List Version → Maybe Review
activeApplied state rows with R.active state
... | nothing = nothing
... | just key with rows
...   | [] = nothing
...   | row ∷ rest = just (Version.applied row)

appendSelectsApplied : ∀ identity before requested applied →
  activeApplied (World.cells (append identity before requested applied) identity)
    (World.histories (append identity before requested applied) identity) ≡ just applied
appendSelectsApplied identity before requested applied
  rewrite Cells.write-own identity (R.commit (World.cells before identity) (Keys.review requested)) (World.cells before)
        | installedHistory identity before requested applied
        | R.committed-contribution-active (World.cells before identity) (Keys.review requested) = refl

correctionRetracts : ∀ identity before →
  activeApplied (World.cells (correct identity before) identity) (World.histories (correct identity before) identity) ≡ nothing
correctionRetracts identity before
  rewrite Cells.write-own identity (R.correct (World.cells before identity)) (World.cells before)
        | R.stale-contribution-inactive (R.correct (World.cells before identity))
            (R.correction-is-pending (World.cells before identity)) = refl
```
