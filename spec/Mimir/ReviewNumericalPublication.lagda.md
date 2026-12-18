# Which belief updates must accompany a decision?

A correction changes both the recorded judgment and the confidence attached
to the beliefs it affects. Prepare both changes privately. Recalculate from
the old and new targets because removing support also changes a belief.

A review moves its support from A to B. If the new probability
for B cannot be stored, keep A, B and the old review unchanged. Report the
failure to the caller. Replaying an already accepted review changes neither
score.

Saving the decision immediately and updating scores later
shortens the transaction, but a reader could see the new judgment alongside
the old confidence. Preparing both costs work before publication and leaves
one coherent result even when calculation fails. A contradiction alone adds
no numerical support. Dependency edges do affect their target.

Withdrawing the last defeat of a belief can change its posterior even when the
replacement review contains no links at all. Computing only from the replacement
would miss that belief. `oldTargets` keeps the prior contributions available when
selecting work.

```agda
{-# OPTIONS --safe #-}
-- Complete review publication includes recomputed posteriors. Failed numeric
-- preparation supplies no proposed world to commit. Replay never recomputes.
module Mimir.ReviewNumericalPublication where

open import Data.Float.Base using (Float)
open import Data.Bool using (Bool)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Nat using (ℕ)
open import Mimir.UUIDGroups using (UUID)
open import Data.Integer using (ℤ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import Mimir.ExperienceSchema using (Experience)
open import Mimir.ReviewSchema using (Review; Link; Relation; contradicts; supports; causes; defeats)
open import Mimir.LearningCandidates using (Candidate)
import Mimir.Validation as Validation
import Mimir.CandidateGraph as Graph
import Mimir.CandidateRegistry as Registry
import Mimir.ReviewResolution as Resolution
import Mimir.ReviewLedger as Ledger
import Mimir.ReviewPlanning as Planning
import Mimir.ReviewPreparationPublication as Publication
import Mimir.LearningRecompute as Recompute
import Mimir.PosteriorComputation as Posterior

linkTargets : List Link → List UUID
linkTargets [] = []
linkTargets (l ∷ ls) with Link.relation l
... | contradicts = linkTargets ls
... | supports = Link.to l ∷ linkTargets ls
... | causes = Link.to l ∷ linkTargets ls
... | defeats = Link.to l ∷ linkTargets ls

targets : Review → List UUID
targets r = map Mimir.ReviewSchema.Feedback.beliefID (Review.feedbacks r) ++ linkTargets (Review.links r)

oldTargets : Maybe Review → List UUID
oldTargets nothing = []
oldTargets (just r) = targets r

data NumericFailure : Set where
  foreignTarget invalidInput invalidWrite : NumericFailure

module For (calculation : Posterior.Calculation)
  (before : Publication.World) (current : Experience) (requested : Review)
  (clock : Candidate → ℤ)
  (unique : Registry.IDs.Unique (map Graph.nodeID (Publication.World.nodes before)))
  (expected : ℕ) (experienceIDs : List UUID) (ground : List (UUID × Float)) where

  module P = Planning.For before current requested clock unique expected
  module F = P.F

```

Numerical failure gets its own outcome. A structurally valid request may still
produce values that cannot be stored. Publishing its graph changes first would
strand them alongside stale numbers. The two preservation results below also
distinguish this failure from a successful replay, which already has an answer and
needs no new publication.

```agda
  data Decision : Set where
    refused : Validation.Fault → Decision
    numericFailure : NumericFailure → Decision
    replay : P.Replayed → Decision
    fresh : (selected : F.Fresh expected) → (nodes : List Graph.Node) →
      (map Graph.nodeID nodes ≡ map Graph.nodeID (Publication.World.nodes (F.publish selected))) →
      Bool → Decision

  -- The identity proof is about the actual calculated node list, not a
  -- caller-supplied assertion that numeric code preserves graph identity.
  complete : (selected : F.Fresh expected) → Decision
  complete selected with Recompute.run calculation project roots
    (Publication.World.nodes staged) (Publication.World.edges staged)
    (Recompute.activeReviews project experienceIDs (Publication.World.ledger staged)) ground
    in calculated
    where
    staged = F.publish selected
    project = Experience.project current
    roots = oldTargets F.prior ++ targets (F.P.materialized (F.Fresh.preparation selected))
  ... | Recompute.foreignTarget = numericFailure foreignTarget
  ... | Recompute.invalidNumericInput = numericFailure invalidInput
  ... | Recompute.invalidNumericWrite = numericFailure invalidWrite
  ... | Recompute.recomputed nodes limit = fresh selected nodes (Recompute.runPreservesIdentities calculation (Experience.project current)
     (oldTargets F.prior ++
      targets (F.P.materialized (F.Fresh.preparation selected)))
     (Publication.World.nodes (F.publish selected))
     (Publication.World.edges (F.publish selected))
     (Recompute.activeReviews (Experience.project current) experienceIDs
      (Publication.World.ledger (F.publish selected)))
     ground nodes limit calculated) limit

  plan : (Candidate → UUID) → Decision
  plan identities with P.plan identities
  ... | P.refused failure = refused failure
  ... | P.replay receipt = replay receipt
  ... | P.fresh selected = complete selected

  proposed : Decision → Publication.World
  proposed (refused failure) = before
  proposed (numericFailure failure) = before
  proposed (replay receipt) = before
  proposed (fresh selected nodes same limit) = record (F.publish selected) { nodes = nodes }

  preservesIdentity : ∀ selected nodes same limit →
    Registry.IDs.Unique (map Graph.nodeID (Publication.World.nodes (proposed (fresh selected nodes same limit))))
  preservesIdentity selected nodes same limit = subst Registry.IDs.Unique (sym same)
    (F.P.proposedUnique (F.P.Prepared.reservation (F.Fresh.preparation selected)))

  numericFailureCannotPublish : ∀ failure → proposed (numericFailure failure) ≡ before
  numericFailureCannotPublish failure = refl

  replayCannotPublish : ∀ receipt → proposed (replay receipt) ≡ before
  replayCannotPublish receipt = refl
```
