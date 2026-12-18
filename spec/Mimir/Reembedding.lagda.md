# How are missing search vectors restored?

Prepare missing vectors for the selected records. A vector generated for an
earlier statement cannot be attached to a different statement just because its
position is unchanged.

After losing a commit reply, a fresh run checks which current
statements still lack vectors.

Replaying a saved batch avoids fresh selection but can overwrite
work or use obsolete text.

At commit time compare the entire missing set, including the source text.
For example, a concurrent backfill of A while A and B are being prepared
invalidates the batch. Replacing A would destroy somebody else's result.
Cancelling the batch costs a retry but keeps the count exact. Comparing only
membership would accept A twice, so the proposed keys must also be unique.
The provider response is paired with its request text. This checks association,
without assuming that a vector is a good representation of the text.

Suppose a batch needs three new vectors and the provider returns two. Saving those
two would make progress visible sooner but would require readers to recognize a
partly refreshed collection. The preparation step checks the keys against the
requested rows before handing the result to the transaction.

```agda
{-# OPTIONS --safe #-}
-- Re-embedding prepares the whole current missing-vector selection privately
-- and publishes it once. It never saves partial progress for a later run.
module Mimir.Reembedding where

open import Data.Bool using (Bool; not)
open import Data.Float.Base using (Float)
open import Data.List using (List; []; _∷_; _++_; map; filterᵇ; length)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.UUIDGroups using (UUID)
open import Mimir.Text using (Text)
import Data.String
import Data.List.Relation.Unary.Any
import Mimir.ApplicationStore as Store
import Mimir.CandidateGraph as Graph
import Mimir.RetrievalRanking as Ranking
import Mimir.DatabaseTransaction as DB
import Mimir.Recovery as Recovery

missing : Store.World → List UUID
missing before = Ranking.unique (map Graph.BeliefValues.identity
  (filterᵇ (λ belief → not (Ranking.member (Graph.BeliefValues.identity belief)
    (map proj₁ (Store.World.beliefVectors before)))) (Store.beliefs before)))

-- The indexing is association, not numeric identity or UUID order. Every
-- selected belief has exactly its own nonempty prepared vector.
data PreparedVectors : List UUID → Set where
  none : PreparedVectors []
  prepared : ∀ id ids → Text → Float → List Float → PreparedVectors ids → PreparedVectors (id ∷ ids)

rows : ∀ {ids} → PreparedVectors ids → List (UUID × Store.Vector)
rows none = []
rows (prepared id ids source first rest remaining) = (id , first ∷ rest) ∷ rows remaining

preparedKeysMatch : ∀ ids (material : PreparedVectors ids) → map proj₁ (rows material) ≡ ids
preparedKeysMatch [] none = refl
preparedKeysMatch (id ∷ ids) (prepared .id .ids source first rest remaining)
  rewrite preparedKeysMatch ids remaining = refl

data Preparation : Set where
  needsInput : Text → Text → Preparation
  ready : ∀ ids → PreparedVectors ids → Preparation

data Result : Set where
  reembedded : ℕ → Result
  needsDecision : Text → Text → Result

SameSelection : List UUID → Store.World → Set
SameSelection selected before = Ranking.unique selected ≡ selected ×
  (∀ id → Ranking.member id selected ≡ Ranking.member id (missing before))

SourcesMatch : ∀ {ids} → PreparedVectors ids → Store.World → Set
SourcesMatch none before = ⊤
SourcesMatch (prepared id ids source first rest remaining) before =
  Data.List.Relation.Unary.Any.Any
    (λ b → Graph.BeliefValues.identity b ≡ id × Graph.BeliefValues.content b ≡ source)
    (Store.beliefs before) × SourcesMatch remaining before

selectedOnce : ∀ ids before → SameSelection ids before → Ranking.unique ids ≡ ids
selectedOnce ids before (unique , members) = unique

publish : ∀ {ids} → PreparedVectors ids → Store.World → Store.World
publish material before = record before { beliefVectors = rows material ++ Store.World.beliefVectors before }

beliefValuesUnchanged : ∀ ids (material : PreparedVectors ids) before →
  Store.nodes (publish material before) ≡ Store.nodes before
beliefValuesUnchanged ids material before = refl

module Operation (ids : List UUID) (material : PreparedVectors ids) where
  Reply = Text ⊎ DB.Receipt

  answer : Reply → Result
  answer (inj₁ reason) = needsDecision reason
    (Data.String.toList "No prepared vectors were published. Resolve the reported prerequisite and retry re-embedding from the beginning.")
  answer (inj₂ DB.aborted) = needsDecision
    (Data.String.toList "Re-embedding was rolled back; no prepared vectors were published.")
    (Data.String.toList "Check whether the selection or its ownership changed, resolve the reported prerequisite, and retry the command from the beginning.")
  answer (inj₂ DB.committed) = reembedded (length ids)

  Successful : Result → Set
  Successful (reembedded _) = ⊤
  Successful (needsDecision _ _) = ⊥

  Atomic : Store.World → ⊤ → Reply → Store.World → Set
  Atomic before tt (inj₁ _) after = after ≡ before
  Atomic before tt (inj₂ DB.aborted) after = after ≡ before
  Atomic before tt (inj₂ DB.committed) after = (SameSelection ids before × SourcesMatch material before) ×
    DB.Atomic before (publish material before) DB.committed after

  module R = Recovery Store.World ⊤ Result (λ _ → ⊤) (λ _ → Reply) Atomic
    (λ before after → after ≡ before) (λ _ _ → Store.World)
    (λ _ _ after → after) (λ _ after → after) Successful (λ _ → ⊤)

  succeeds : ∀ before reply after → Atomic before tt reply after →
    Successful (answer reply) → after ≡ publish material before
  succeeds before (inj₁ _) after receipt ()
  succeeds before (inj₂ DB.aborted) after receipt ()
  succeeds before (inj₂ DB.committed) after (selected , DB.committedAll) confirmed = refl

  failsUnchanged : ∀ before reply after → Atomic before tt reply after →
    ¬ Successful (answer reply) → after ≡ before
  failsUnchanged before (inj₁ _) after unchanged _ = unchanged
  failsUnchanged before (inj₂ DB.aborted) after unchanged _ = unchanged
  failsUnchanged before (inj₂ DB.committed) after receipt impossible = ⊥-elim (impossible tt)

  call : R.FinalCall ⊤
  call = record
    { effect = λ _ → tt ; answer = λ _ → answer
    ; expected = λ _ before _ → publish material before
    ; success = λ _ before reply after receipt confirmed _ → succeeds before reply after receipt confirmed
    ; failureUnchanged = λ _ → failsUnchanged
    ; crashUnchanged = λ _ _ unchanged → unchanged
    }
  module Proof = R.FinalPublication call
  recovery : R.Recoverable ⊤
  recovery = Proof.finalPublication
```

## What if the acknowledgement is lost?

The transaction proof above applies to a definite outcome. The caller can
lose its connection after sending COMMIT. For example, all prepared rows
may already be visible on a new connection even though the caller got an
error. Report uncertainty and direct the caller to rerun `mimir reembed`.
The retry reads the current missing set on a fresh connection. Blindly
replaying the old batch saves a read but can overwrite newer work. Claiming
rollback could also mislead an operator investigating already visible rows.

Losing the reply after the final write creates uncertainty for the caller.
`noPartialOutcome` restricts the possible worlds even in that case. The caller still
needs evidence to choose between them. Retrying on the assumption that every lost
reply means rollback would conflate a communication failure with a storage decision.

```agda
module Acknowledgement (ids : List UUID) (material : PreparedVectors ids) where
  module Tx = Operation ids material
  data Observation : Set where
    received : Tx.Reply → Observation
    lost : Observation

  observe : Observation → Result
  observe (received reply) = Tx.answer reply
  observe lost = needsDecision (Data.String.toList "The backfill commit outcome is unknown.")
    (Data.String.toList "Run mimir reembed again to check the current missing vectors.")

  Possible : Store.World → Observation → Store.World → Set
  Possible before (received reply) after = Tx.Atomic before tt reply after
  Possible before lost after = Tx.Atomic before tt (inj₂ DB.aborted) after ⊎
                              Tx.Atomic before tt (inj₂ DB.committed) after

  noPartialOutcome : ∀ before after → Possible before lost after →
    (after ≡ before) ⊎ (after ≡ publish material before)
  noPartialOutcome before after (inj₁ rollback) = inj₁ rollback
  noPartialOutcome before after (inj₂ receipt) =
    inj₂ (Tx.succeeds before (inj₂ DB.committed) after receipt tt)
```
