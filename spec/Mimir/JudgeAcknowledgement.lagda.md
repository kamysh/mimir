# What evidence must accompany a batch receipt?

Require a valid stored observation and an acknowledgement for the same selected
revision. A worker reporting success for a different revision provides neither.

Confirm each selected observation against the database. Match identity, project
and source revision. Require the source to be marked reviewed and the decision
revision to have advanced. Record a changed source separately. When readback
fails, restore the read before deciding whether to write again.

**Example.** A model reports success for two observations. The database confirms
one, while the other is still pending. Report one confirmation. Neither the first
success nor the model message can close the other observation.

**Tradeoffs.** Trusting a success message saves a read. A lost reply or an
optimistic claim could then lose work or create duplicates. Readback costs another
request and establishes which observation actually changed.

## Formal specification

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
