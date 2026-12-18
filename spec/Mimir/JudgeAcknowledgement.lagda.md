# What evidence must accompany a batch receipt?

Require a valid stored observation and an acknowledgement for the same selected
revision. A worker reporting success for a different revision provides neither.

The receipt names a different experience from the selection. It
cannot confirm this item.

Counting replies alone cannot establish identity.

If the source is unchanged, an old review might still be present. Looking up only
the experience identifier will find it. `Evidence` carries the observed snapshot and
its validity together with the acknowledgement. The projections `sameExperience`,
`sameSourceRevision` and `newReviewRevision` identify the three comparisons a caller
can rely on.

```agda
{-# OPTIONS --safe #-}
module Mimir.JudgeAcknowledgement where

open import Data.Integer using (_<_)
open import Data.List using (List; map)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Mimir.UUIDGroups using (UUID)
import Mimir.ReviewObservation as Observation

record Evidence (p : Observation.Pin) : Set where
  constructor evidence
  field
    snapshot : Observation.Snapshot
    valid : Observation.SnapshotValid snapshot
    acknowledgement : Observation.Ack p snapshot

-- This is proof carried by the specification, not a stored database field.
record BatchEvidence (identities : List UUID) : Set where
  constructor batchEvidence
  field
    pins : List Observation.Pin
    selected : map Observation.Pin.identity pins ≡ identities
    confirmed : All Evidence pins

sameExperience : ∀ p (e : Evidence p) → Observation.IdentityMatches p (Evidence.snapshot e)
sameExperience p e = Observation.confirmationPinsIdentity p (Evidence.snapshot e) (Evidence.acknowledgement e)

sameSourceRevision : ∀ p (e : Evidence p) →
  Observation.Snapshot.revision (Evidence.snapshot e) ≡ Observation.Pin.sourceRevision p
sameSourceRevision p e = Observation.confirmationPinsSource p (Evidence.snapshot e) (Evidence.acknowledgement e)

newReviewRevision : ∀ p (e : Evidence p) →
  Observation.Pin.reviewRevision p < Observation.Snapshot.reviewRevision (Evidence.snapshot e)
newReviewRevision p e = Observation.confirmationRequiresNewReview p (Evidence.snapshot e) (Evidence.acknowledgement e)
```
