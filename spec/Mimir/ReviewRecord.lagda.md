# Correcting a review

A review interprets one saved revision of an experience. The request names
that source revision and supplies the last review revision the caller has
seen. The first review uses expected review revision zero. These are
different numbers. A new observation requires the judge to reassess the
source, while a competing review requires the caller to reconcile its changes
with the current judgment.

For example, if a second reviewer has already replaced review 1 with
review 2, a different submission based on review 1 is refused. Read
`get_learning_review`, reconcile the changes, and submit against revision 2.
If the experience itself has changed, use `get_experience` and re-evaluate
the evidence before submitting. Both refusals name the stale field.

An identical request for the current source, with the current review
revision or its immediate predecessor, returns the saved result. It adds
no contributions and keeps the candidate bindings. Changing a review
keeps the prior version in history and replaces its active contributions
and links. Extracted identities and quotations remain tied to the original
observations. The corrected review, updated assessments, and affected
belief values become visible together on commit.

[ReviewPlanning](ReviewPlanning.lagda.md) checks the source, freshness, and
replay conditions. [ReviewPreparationPublication](ReviewPreparationPublication.lagda.md)
connects the new review to the approved contributions and links.
[LearningOperations](LearningOperations.lagda.md) supplies the transaction and
requires a commit for a fresh result. New beliefs also require
[prepared grounding and embedding](ReviewBeliefPreparation.lagda.md).
[The Rust store](../../crates/core/src/store/learning.rs) rechecks both
revisions inside the locked transaction before accepting a changed review.

After an experience correction, an old draft names the previous source revision even if its review counter is unchanged.

A review counter alone is easier to compare but cannot detect changed evidence. Check both revisions before planning the update.

The expected review revision crosses a boundary between signed storage and natural
numbers. Taking its magnitude too soon would let minus one claim to be revision one.
The outer `plan` checks the sign and leaves room for a successor below or at the
signed maximum before conversion.

```agda
{-# OPTIONS --safe #-}
module Mimir.ReviewRecord where

import Mimir.StructuredLearning as S
import Mimir.ExperienceSchema as X
import Mimir.LearningCandidates as C
import Data.Nat as Nat
open import Data.Bool using (Bool; true; false; _∧_)
open import Data.List using (List; []; _∷_; map; _++_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc)
open import Mimir.UUIDGroups using (UUID)
open import Data.Integer using (ℤ; +_; ∣_∣)
import Data.Integer.Properties as Integer
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.ReviewSchema using (Review; Storage; storage; dispositions; learning)
open import Mimir.LearningCandidates using (Candidate)
import Mimir.Validation as Validation
import Mimir.LearningStore as Store
import Mimir.ExperienceRead as Read
import Mimir.ExperienceRecord as Record
import Mimir.ReviewObservation as Observation
import Mimir.ReviewPreparationPublication as Publication
import Mimir.ReviewNumericalPublication as Numerical
import Mimir.PosteriorComputation as Posterior
import Mimir.CandidateGraph as Graph
import Mimir.CandidateRegistry as Registry
import Mimir.CandidateReview as Candidates
import Mimir.RevisionBounds as Bounds


```

## Retain independent uses

The judge cites a position in the pinned evidence. For example, a procedure
may have been deleted since submission. Check visibility again under the
publication lock, using the same project and global rules as admission.
Check a fresh decision only. A replay of an already committed review
must still return its receipt after a later deletion. The reporter owns
the target, so there is no second UUID in the judge response.

```agda
useAllowed : X.Experience → Review → List Graph.Node → Bool
useAllowed e r nodes with Review.choice r | X.Experience.patternID e | Review.candidates r
... | just S.accept | just _ | C.patternCandidate _ _ _ ∷ _ = false
... | just S.reinforce | just id | [] with Review.citation r | Review.feedbacks r |
  X.Experience.outcome e | Record.patternAllowed (X.Experience.project e) id nodes
...   | _ | _ | X.unknown | _ = false
...   | just i | [] | _ | just true = does (i Nat.<? Data.List.length (X.Experience.evidence e))
...   | _ | _ | _ | _ = false
useAllowed e r nodes | just S.reinforce | _ | _ = false
useAllowed e r nodes | _ | _ | _ = true

missingUseRefused : ∀ e r nodes → Review.choice r ≡ just S.reinforce →
  X.Experience.patternID e ≡ nothing → useAllowed e r nodes ≡ false
missingUseRefused e r nodes chosen missing rewrite chosen | missing = refl

linkedCopyRefused : ∀ e r nodes id k situation approach rest →
  Review.choice r ≡ just S.accept → X.Experience.patternID e ≡ just id →
  Review.candidates r ≡ C.patternCandidate k situation approach ∷ rest →
  useAllowed e r nodes ≡ false
linkedCopyRefused e r nodes id k situation approach rest chosen linked declared
  rewrite chosen | linked | declared = refl
```

## Historical acknowledgements

A routine successful check may add no knowledge. Require the same complete
accounting of all items before acknowledging it. Advance the revision
counters so a disconnected caller can verify completion. Keep only the
unresolved item positions on the current experience.
An equal retry compares those decisions on the same revision. A new source
revision supersedes the marker. Never append a review or timestamp solely
for an explanation. The upgrade applies the same distinction to older rows.
For example, acknowledging a repeated observation should neither create a
belief nor cause the watcher to select it again.

```agda
stamp : Storage → Store.ReviewTime → List Store.ReviewTime → List Store.ReviewTime
stamp (dispositions _) _ times = times
stamp (learning _) t times = t ∷ times

noEmptyHistory : ∀ cs time history → stamp (dispositions cs) time history ≡ history
noEmptyHistory cs time history = refl

data Failure : Set where
  invalid : Validation.Fault → Failure
  invalidExpected missingExperience incoherentSnapshot : Failure
  numeric : Numerical.NumericFailure → Failure

data Decision : Set where
  rejected : Failure → Decision
  replay : Observation.Snapshot → Decision
  fresh : Store.World → Observation.Snapshot → Bool → Decision

module For (calculation : Posterior.Calculation)
  (before : Store.World) (old : Observation.Snapshot) (requested : Review)
  (expected : ℕ) (clock : Candidate → ℤ) (now : ℤ)
  (unique : Registry.IDs.Unique (map Graph.nodeID (Publication.World.nodes (Store.World.publication before)))) where

  module N = Numerical.For calculation (Store.World.publication before) (Observation.Snapshot.experience old)
    requested clock unique expected (Store.identities before) (Store.World.grounding before)

  receiptItems = Observation.Snapshot.itemIDs old ++ Observation.itemBindings (Review.extracted requested)

  convert : N.Decision → Decision
  convert (N.refused failure) = rejected (invalid failure)
  convert (N.numericFailure failure) = rejected (numeric failure)
  convert (N.replay receipt) = replay (record old { candidateIDs = N.P.replayBindings receipt ; itemIDs = receiptItems })
  convert d@(N.fresh selected nodes same limit) with useAllowed (Observation.Snapshot.experience old)
    requested (Publication.World.nodes (Store.World.publication before))
  ... | false = rejected (invalid (Validation.fault (Validation.key "decision" ∷ [])
    Validation.unsupportedCombination "Reinforce a visible recorded procedure with one cited outcome and no new candidate."))
  ... | true = fresh
    (record before
      { publication = N.proposed d
      ; current = Store.reviewed (record result { candidateIDs = [] ; itemIDs = Observation.Snapshot.itemIDs old }) (Store.World.current before)
      ; reviewTimes = stamp (storage requested) (Store.reviewTime (Review.experienceID requested) (suc expected) now) (Store.World.reviewTimes before) }) result limit
    where
    result = record old
      { reviewRevision = + suc expected
      ; reviewedRevision = Observation.Snapshot.revision old
      ; itemIDs = receiptItems
      ; candidateIDs = Candidates.Prepared.bindings
          (N.F.P.Prepared.reservation (N.F.Fresh.preparation selected)) }

  plan : (Candidate → UUID) → Decision
  plan identities = convert (N.plan identities)

```

Existence of the experience is only the first check. A malformed snapshot, a
snapshot inconsistent with the store and duplicate graph identities each prevent
selecting a reliable starting point. Rejecting them costs an extra validation pass
but prevents an arbitrary duplicate from becoming authoritative. At the end
`proposed` changes the world only for a fresh decision.

```agda
checkState : (calculation : Posterior.Calculation) → Store.World → Observation.Snapshot → Review → ℕ → (Candidate → ℤ) → ℤ → (Candidate → UUID) → Decision
checkState calculation before old requested expected clock now identities with Observation.checkSnapshot old
... | Validation.rejected failure refutation = rejected (invalid failure)
... | Validation.accepted valid with Record.coherent before old
...   | false = rejected incoherentSnapshot
...   | true with Registry.IDs.checkUnique (map Graph.nodeID (Publication.World.nodes (Store.World.publication before)))
...     | Validation.rejected failure refutation = rejected (invalid failure)
...     | Validation.accepted unique = For.plan calculation before old requested expected clock now unique identities

plan : (calculation : Posterior.Calculation) → Store.World → Review → ℤ → (Candidate → ℤ) → ℤ → (Candidate → UUID) → Decision
plan calculation before requested expected clock now identities with does ((+ 0) Integer.≤? expected) ∧ does (expected Integer.<? (+ Bounds.i64Maximum))
... | false = rejected invalidExpected
... | true with Read.get (Review.experienceID requested) (Store.World.current before)
...   | nothing = rejected missingExperience
...   | just old = checkState calculation before old requested ∣ expected ∣ clock now identities

proposed : Store.World → Decision → Store.World
proposed before (rejected failure) = before
proposed before (replay receipt) = before
proposed before (fresh after receipt limit) = after

replayPreservesStore : ∀ before receipt → proposed before (replay receipt) ≡ before
replayPreservesStore before receipt = refl

rejectionPreservesStore : ∀ before failure → proposed before (rejected failure) ≡ before
rejectionPreservesStore before failure = refl
```
