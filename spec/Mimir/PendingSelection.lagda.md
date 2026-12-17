# How much pending work may be selected?

Apply holds to their recorded source revision. An identifier can have a newer
revision awaiting work even while an older revision remains in the hold history.

Subscribe before scanning so work arriving during startup is visible. Reconcile
holds against current observations. Select only eligible work within capacity and
project scope. After progress, check again. Wait when nothing can advance. A
restored connection must subscribe and scan afresh.

**Example.** One observation needs a decision from a person. Another has all its
evidence. Set the first aside and process the second. When the answer arrives,
reconsider only the relevant hold.

**Tradeoffs.** Retrying the first item until it succeeds is simple but can block
an entire project. Tracking separate holds requires reconciliation and lets
independent work continue.

## Formal specification

```agda
{-# OPTIONS --safe #-}
module Mimir.PendingSelection where

open import Data.List using (List; map)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _≟_)
open import Data.Integer using (_<_)
import Data.Integer.Properties as Integer
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Mimir.Text using (Text)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Mimir.Validation
open import Mimir.Collections using (module Equality)
open import Mimir.ExperienceSchema using (Experience)
import Mimir.ReviewObservation as Observation

module IDs = Equality UUID _≟UUID_

identity : Observation.Snapshot → UUID
identity s = Experience.identity (Observation.Snapshot.experience s)

Pending : Observation.Snapshot → Set
Pending s = Observation.Snapshot.reviewedRevision s < Observation.Snapshot.revision s

Eligible : List UUID → Observation.Snapshot → Set
Eligible excluded s = Pending s × IDs.Absent (identity s) excluded

checkEligible : ∀ excluded s → Checked (Eligible excluded s)
checkEligible excluded s = combine
  (check (fault Data.List.[] staleRevision "pending selection returned an already reviewed source revision")
    (Observation.Snapshot.reviewedRevision s Integer.<? Observation.Snapshot.revision s))
  (check (fault Data.List.[] wrongIdentity "pending selection returned an excluded experience")
    (IDs.absent? (identity s) excluded))

Valid : Maybe ℕ → Maybe Text → List UUID → List Observation.Snapshot → Set
Valid limit scope excluded batch = Observation.BatchValid limit scope batch × All (Eligible excluded) batch

validate : ∀ limit scope excluded batch → Checked (Valid limit scope excluded batch)
validate limit scope excluded batch = combine (Observation.validateBatch limit scope batch)
  (allChecked (checkEligible excluded) batch)

everySelectedIsPending : ∀ {limit scope excluded batch} → Valid limit scope excluded batch → All Pending batch
everySelectedIsPending (batchValid , eligible) = All.map proj₁ eligible

noSelectedIsExcluded : ∀ {limit scope excluded batch} → Valid limit scope excluded batch →
  All (λ s → IDs.Absent (identity s) excluded) batch
noSelectedIsExcluded (batchValid , eligible) = All.map proj₂ eligible

excludedNeverEligible : ∀ excluded s → IDs.Present (identity s) excluded → Eligible excluded s → ⊥
excludedNeverEligible excluded s present (pending , absent) = IDs.presentAbsentContradiction present absent

validSelectionNeverRejected : ∀ limit scope excluded batch → Valid limit scope excluded batch →
  reported (validate limit scope excluded batch) ≡ Data.List.[]
validSelectionNeverRejected limit scope excluded batch = noFalseRejection (validate limit scope excluded batch)
```
