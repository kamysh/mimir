# Which relationships disappear with a node?

Remove an identified node under the same serialization policy as competing
changes. A concurrent link must not survive with a missing endpoint.

Removing one endpoint also removes its incident edges.

Keeping those edges for convenience would let traversal reach a
missing node.

Consider a test that finishes while its worker still holds a reference to the parent
node. Removing the node first lets the worker recreate children after cleanup.
Waiting costs a synchronization step and gives the owner a point at which it can
safely issue the request. The order also matters when accounting for what was
actually removed.

```agda
{-# OPTIONS --safe #-}
-- Explicit identity deletion uses the same advisory lock as learning writes.
-- Candidate retirement, detach, vector deletion and affected posterior updates
-- are one proposed publication. Historical observations are not rewritten.
module Mimir.GraphDeletion where

import Mimir.DatabaseAdvisoryLock as SharedLock

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map; filterᵇ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Relation.Nullary using (does)
open import Mimir.Text using (Text)
import Mimir.ApplicationStore as Store
import Mimir.CandidateGraph as Graph
import Mimir.GraphRecords as Records
import Mimir.RetrievalRanking as Ranking
import Mimir.ReviewEdges as Edges
import Mimir.LearningRecompute as Recompute
import Mimir.PosteriorComputation as Posterior
import Mimir.LearningStore as Learning
import Mimir.ReviewPreparationPublication as Publication
import Mimir.LearningTransaction as Transaction

data Kind : Set where belief patternNode : Kind

exists : Kind → UUID → Store.World → Bool
exists belief id state with Ranking.lookup id (Store.beliefs state)
... | nothing = false
... | just _ = true
exists patternNode id state with Records.getPattern id (Store.patterns (Store.nodes state))
... | nothing = false
... | just _ = true

children : UUID → Store.World → List UUID
children id state = Ranking.unique (map Edges.Edge.to
  (filterᵇ (λ e → does (id ≟UUID Edges.Edge.from e))
    (Publication.World.edges (Learning.World.publication (Store.World.learning state)))))

data Failure : Set where
  storageFailure : Text → Failure
  foreignTarget invalidNumericInput invalidNumericWrite : Failure

module Operation (database : ℕ) (calculation : Posterior.Calculation) where
  module T = Transaction.Over Store.World Bool Failure database SharedLock.learningKey

  finish : Store.World → Recompute.Result → T.Decision
  finish state (Recompute.recomputed nodes warning) = T.replace (Store.setNodes nodes state) true
  finish state Recompute.foreignTarget = T.reject foreignTarget
  finish state Recompute.invalidNumericInput = T.reject invalidNumericInput
  finish state Recompute.invalidNumericWrite = T.reject invalidNumericWrite

  delete : Kind → UUID → Store.World → T.Decision
  delete kind id state with exists kind id state
  ... | false = T.replay false
  ... | true with kind
  ...   | patternNode = T.replace (Store.removeNodes (id ∷ []) true state) true
  ...   | belief = finish proposed (Recompute.runGlobal calculation (children id state)
    (Store.nodes proposed) (Publication.World.edges pub)
    (Recompute.activeReviewsScoped nothing (Learning.identities learn) (Publication.World.ledger pub))
    (Store.groundingMasses proposed))
    where
    proposed = Store.removeBeliefVectors (id ∷ []) (Store.removeNodes (id ∷ []) true state)
    learn = Store.World.learning proposed
    pub = Learning.World.publication learn

  module Run (kind : Kind) (id : UUID) where
    module P = T.Plan (delete kind id)
    module Laws = T.Laws (delete kind id)
    start = P.start

    lockBeforeMutation : T.Scoped T.outside start
    lockBeforeMutation = Laws.startScoped

  -- A sweep prepares every deletion privately, then publishes once. A
  -- rejection anywhere discards the whole proposed batch.
  module Batch where
    module S = Transaction.Over Store.World ℕ Failure database SharedLock.learningKey

    counted : S.Decision → S.Decision
    counted (S.reject failure) = S.reject failure
    counted (S.replay count) = S.replay (suc count)
    counted (S.replace proposed count) = S.replace proposed (suc count)

    plan : List UUID → Store.World → S.Decision
    plan [] before = S.replace before 0
    plan (id ∷ ids) before with delete belief id before
    ... | T.reject failure = S.reject failure
    ... | T.replay false = plan ids before
    ... | T.replay true = counted (plan ids before)
    ... | T.replace proposed false = plan ids proposed
    ... | T.replace proposed true = counted (plan ids proposed)

    module Certified (ids : List UUID) = S.RecoveryPlan (plan ids)
```

## Who removes a temporary global belief?

A watcher test can create a global belief to check how a review handles a
source outside its project. Keep the UUID returned at creation. Once the
watcher has stopped, use the single belief deletion above on that UUID.
Require confirmation that the row was removed before reporting success.
A missing row or a storage error leaves the fixture unable to confirm
that it controlled the lifetime of its own record.

For example, a later reader expecting two project facts and one global
fact will see four if the watcher leaves its global fact behind. Cleaning
the project alone misses global records. Clearing every global fact would
also remove other tests’ data. Tracking one UUID requires keeping the
creation result until shutdown and preserves independent fixtures.

The fixture models two independent checks. `onlyOwnerAfterStop` limits who may
request deletion and when. `removalRequired` deals with the result. Even an
authorized request can lose its response. Treating silence as confirmation would
allow a later run to inherit the old fixture.

```agda
module Fixture where
  open import Relation.Binary.PropositionalEquality using (_≡_; refl)
  open import Data.Product using (_×_; _,_)

  data Phase : Set where observing stopped : Phase

  request : UUID → Phase → Maybe UUID
  request owned observing = nothing
  request owned stopped = just owned

  onlyOwnerAfterStop : ∀ owned phase target → request owned phase ≡ just target →
    (phase ≡ stopped) × (target ≡ owned)
  onlyOwnerAfterStop owned observing target ()
  onlyOwnerAfterStop owned stopped .owned refl = refl , refl

  -- An absent reply includes a failed storage operation.
  confirmed : Maybe Bool → Bool
  confirmed nothing = false
  confirmed (just removed) = removed

  removalRequired : ∀ reply → confirmed reply ≡ true → reply ≡ just true
  removalRequired nothing ()
  removalRequired (just false) ()
  removalRequired (just true) refl = refl
```
