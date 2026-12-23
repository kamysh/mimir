# What happens to existing vectors?

Keep the old values intact. An owner alone cannot attest to the source
text, encoder revision or output. Store the encoder name and digests of
the exact UTF-8 input and PostgreSQL vector bytes with each publication.
A missing receipt or any mismatch enters repair. Guessing a version for
an old vector could silently mix models. Recomputing once costs time but
does not falsely certify an old row. Never send stored text to a hosted
service automatically.

# Which migration identities and changes belong together?

Identify the ordered changes shipped together. A server with an older history
must distinguish changes still due from changes already applied.

A new change depends on an earlier migration. Keep that dependency
with its identity.

Inferring order from the latest script would leave older
installations without a reliable upgrade path.

The manifest fixes the names and dependencies against which an installation is
assessed. A latest-version integer would erase the reason a predecessor matters.
`Pending` describes what remains to publish, while `AtomicPublication` requires a
database observation for the proposed change. Compare `atomicReceipt` and
`rollbackPreserves` to see which states are visible at that boundary.

```agda
{-# OPTIONS --safe #-}
-- Embedded migration manifest and transaction publication. This
-- specifies Mimir's effects, not an axiom that PostgreSQL executed a request.
-- SQL row/graph semantics and legacy sqlx receipt validation are separate.
module Mimir.Migrations where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

data Migration : Set where
  initial searchPath beliefEmbeddings evidenceEdges betaBeliefs learningLedger
    reviewCandidates assessments itemOwners postgresItemAllocation reviewWorkEvents
    postgresExperienceIDs failedReviewTranscripts reviewRepairCases embeddingReceipts searchProjection evidenceOnly structuredLearning procedureReinforcement : Migration

name : Migration → String
name initial = "initial"
name searchPath = "database-search-path"
name beliefEmbeddings = "belief-embeddings"
name evidenceEdges = "evidence-edges"
name betaBeliefs = "beta-beliefs"
name learningLedger = "learning-ledger"
name reviewCandidates = "review-candidates"
name assessments = "learning-assessments"
name itemOwners = "learning-item-owners"
name postgresItemAllocation = "postgres-item-allocation"
name reviewWorkEvents = "review-work-events"
name postgresExperienceIDs = "postgres-experience-ids"
name failedReviewTranscripts = "failed-review-transcripts"
name searchProjection = "search-projection"
name procedureReinforcement = "procedure-reinforcement"
name structuredLearning = "structured-learning"
name evidenceOnly = "evidence-only"
name embeddingReceipts = "embedding-receipts"
name reviewRepairCases = "review-repair-cases"

requires : Migration → List Migration
requires initial = []
requires searchPath = initial ∷ []
requires beliefEmbeddings = searchPath ∷ []
requires evidenceEdges = beliefEmbeddings ∷ []
requires betaBeliefs = evidenceEdges ∷ []
requires learningLedger = betaBeliefs ∷ []
requires reviewCandidates = learningLedger ∷ []
requires assessments = reviewCandidates ∷ []
requires itemOwners = assessments ∷ []
requires postgresItemAllocation = itemOwners ∷ []
requires reviewWorkEvents = postgresItemAllocation ∷ []
requires postgresExperienceIDs = reviewWorkEvents ∷ []
requires failedReviewTranscripts = postgresExperienceIDs ∷ []
requires searchProjection = embeddingReceipts ∷ learningLedger ∷ []
requires procedureReinforcement = structuredLearning ∷ []
requires structuredLearning = evidenceOnly ∷ []
requires evidenceOnly = searchProjection ∷ assessments ∷ postgresItemAllocation ∷ []
requires embeddingReceipts = beliefEmbeddings ∷ []
requires reviewRepairCases = reviewWorkEvents ∷ []

manifest : List Migration
manifest = initial ∷ searchPath ∷ beliefEmbeddings ∷ evidenceEdges ∷
  betaBeliefs ∷ learningLedger ∷ reviewCandidates ∷ assessments ∷ itemOwners ∷
  postgresItemAllocation ∷ reviewWorkEvents ∷ postgresExperienceIDs ∷ failedReviewTranscripts ∷ reviewRepairCases ∷ embeddingReceipts ∷ searchProjection ∷ evidenceOnly ∷ structuredLearning ∷ procedureReinforcement ∷ []

-- The executable lifecycle is MigrationDriver. The former untyped state
-- table was removed because it conflated queued rollback with acknowledgement
-- and reloaded the applied snapshot for each migration.

-- Per-migration SQL and both receipts belong to one pending transaction.
-- Publishing them is one state change; no intermediate state exposes only a
-- receipt or only the schema. The concrete SQL interpreter supplies Schema.
module AtomicPublication (Schema Receipt : Set) where
  record Database : Set where
    constructor database
    field schema : Schema; receipts : List Receipt
  open Database

  record Pending : Set where
    constructor transaction
    field before : Database; staged : Schema; receipt : Receipt
  open Pending

  commit : Pending → Database
  commit tx = database (staged tx) (receipt tx ∷ receipts (before tx))

  rollback : Pending → Database
  rollback tx = before tx

  atomicReceipt : ∀ tx →
    schema (commit tx) ≡ staged tx × receipts (commit tx) ≡ receipt tx ∷ receipts (before tx)
  atomicReceipt tx = refl , refl

  rollbackPreserves : ∀ tx → rollback tx ≡ before tx
  rollbackPreserves tx = refl
```
