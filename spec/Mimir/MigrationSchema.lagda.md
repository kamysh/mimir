# Which changes does the application require?

The [search projection](SearchProjection.lagda.md) depends on the ledger
and the vector receipts. Populate it in the migration transaction.
Keep each review version’s own retired identities. The current review
and source pointers determine which contributions count. For example,
when two reviews retire the same belief, correcting one leaves the
other contribution in force.

Compute the verified dimension from the vector bytes and the output
digest together. A replacement with the old digest loses eligibility.
On a read compare the stored encoder and input digest with the current
model and claim. Cypher can bypass ordinary row triggers. Update the
projection in the transaction that writes the graph. If an older session
writes a graph tuple without updating its projection, read the original
graph and check receipts synchronously in the same snapshot. Filtering
stale rows alone would silently drop the replacement.

A second observation can change the success count of an existing procedure
without adding a lesson. For example, a failed retry counts against that
procedure. Requiring a new candidate would reward copying the procedure.
Removing the check would allow empty reviews. Instead, after staging exists,
`allowProcedureReinforcement` replaces only the review check. It validates
existing rows in place and accepts a separate decision with a reviewer,
a reason, a numeric citation and no other effects. The exact SQL is bound
in [MigrationScriptBinding](MigrationScriptBinding.lagda.md). A row check
cannot see the pinned experience. The review transaction checks the citation
against that revision and verifies the procedure before recording the outcome.

Describe the records that an upgrade must make available. A successful query
against one table does not establish that all required relations exist.

A new review needs durable links from the review to its source
revision.

Checking a table name is fast but says nothing about the required
relationship.

A migration can modify both the structure of a table and the ownership of existing
data. A list of column names would miss defaults, deletion behavior and data repair.
The opening declarations describe the schema vocabulary. Read the later `body` cases
as a mapping from migration identity to the changes under review.

```agda
{-# OPTIONS --safe #-}
-- Embedded application migrations. This is the concrete DDL/data
-- contract supplied to MigrationDriver.executeOriginalSQL; PostgreSQL executes
-- these operations inside the driver's transaction, before both ledger writes.
-- SQL expression arithmetic, collation and NULL semantics are database
-- dependency contracts, not an invented SQL interpreter.
module Mimir.MigrationSchema where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.String using (String; toList)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text)
import Mimir.ItemOwnerBackfill as Historical
import Mimir.ItemOwners as Owners
open import Mimir.Migrations public
  using (Migration; initial; searchPath; evidenceEdges; betaBeliefs; embeddingReceipts; searchProjection; evidenceOnly; structuredLearning; procedureReinforcement; requires)
  renaming (name to migrationName; beliefEmbeddings to embeddingTable; learningLedger to learning;
    reviewCandidates to candidates; assessments to assessment; itemOwners to owners;
    postgresItemAllocation to allocation; reviewWorkEvents to workEvents;
    postgresExperienceIDs to experienceAllocation; failedReviewTranscripts to reviewTranscripts;
    reviewRepairCases to repairCases; manifest to ordered)

data Type : Set where uuid text bigint timestamp jsonb double boolean vector : Type
data Default : Set where noDefault now zero falseDefault postgresUUID : Default
record Column : Set where
  constructor column
  field name : String; type : Type; nullable : Bool; defaultValue : Default

required : String → Type → Column
required name type = column name type false noDefault
optional : String → Type → Column
optional name type = column name type true noDefault

data Expr : Set where
  columnValue : String → Expr
  number : String → Expr -- exact SQL decimal literal, interpreted by PostgreSQL
  literal : String → Expr
  add subtract multiply absolute charLength trimSpaces : List Expr → Expr
  less lessEqual equal between oneOf either isNull : List Expr → Expr

data DeleteAction : Set where restrict cascade : DeleteAction
record ForeignKey : Set where
  constructor references
  field columns : List String; target : String; targetColumns : List String; onDelete : DeleteAction

record Table : Set where
  constructor table
  field
    name : String
    columns : List Column
    primary : List String
    unique : List (List String)
    foreignKeys : List ForeignKey
    checks : List Expr

record Index : Set where
  constructor index
  field name tableName : String; columns : List String; predicate : Maybe Expr

experienceFK : ForeignKey
experienceFK = references ("experience_id" ∷ []) "mimir_experiences" ("id" ∷ []) cascade

chunkVectors beliefVectors : Table
chunkVectors = table "public.chunk_embeddings"
  (required "chunk_id" uuid ∷ optional "embedding" vector ∷ []) ("chunk_id" ∷ []) [] [] []
beliefVectors = table "public.belief_embeddings"
  (required "belief_id" uuid ∷ optional "embedding" vector ∷ []) ("belief_id" ∷ []) [] [] []

experiences : Table
experiences = table "mimir_experiences"
  (required "id" uuid ∷ required "project" text ∷ required "revision" bigint ∷
   column "review_revision" bigint false zero ∷ column "reviewed_revision" bigint false zero ∷
   column "updated_at" timestamp false now ∷ []) ("id" ∷ []) [] []
  (less (number "0" ∷ columnValue "revision" ∷ []) ∷ [])

experienceVersions : Table
experienceVersions = table "mimir_experience_versions"
  (required "experience_id" uuid ∷ required "revision" bigint ∷ required "payload" jsonb ∷
   column "created_at" timestamp false now ∷ []) ("experience_id" ∷ "revision" ∷ []) []
  (experienceFK ∷ []) []

reviewVersions : Table
reviewVersions = table "mimir_review_versions"
  (required "experience_id" uuid ∷ required "revision" bigint ∷ required "experience_revision" bigint ∷
   required "payload" jsonb ∷ column "created_at" timestamp false now ∷ [])
  ("experience_id" ∷ "revision" ∷ []) []
  (experienceFK ∷ references ("experience_id" ∷ "experience_revision" ∷ [])
    "mimir_experience_versions" ("experience_id" ∷ "revision" ∷ []) restrict ∷ []) []

reviewCandidates : Table
reviewCandidates = table "mimir_review_candidates"
  (required "experience_id" uuid ∷ required "candidate_key" text ∷ required "kind" text ∷
   required "node_id" uuid ∷ required "declaration" jsonb ∷ column "retired" boolean false falseDefault ∷ [])
  ("experience_id" ∷ "candidate_key" ∷ []) (("node_id" ∷ []) ∷ []) (experienceFK ∷ [])
  (between (charLength (columnValue "candidate_key" ∷ []) ∷ number "1" ∷ number "128" ∷ []) ∷
   oneOf (columnValue "kind" ∷ literal "belief" ∷ literal "pattern" ∷ []) ∷ [])

unitInterval : String → Expr
unitInterval name = between (columnValue name ∷ number "0" ∷ number "1" ∷ [])

assessments : Table
assessments = table "mimir_assessment_contributions"
  (required "experience_id" uuid ∷ required "review_revision" bigint ∷ required "belief_id" uuid ∷
   required "scope" text ∷ required "rubric" text ∷ required "positive" double ∷ required "negative" double ∷
   required "benefit" double ∷ required "benefit_weight" double ∷ required "payload" jsonb ∷ [])
  ("experience_id" ∷ "review_revision" ∷ "belief_id" ∷ "scope" ∷ "rubric" ∷ []) []
  (references ("experience_id" ∷ "review_revision" ∷ []) "mimir_review_versions"
    ("experience_id" ∷ "revision" ∷ []) cascade ∷ [])
  (unitInterval "positive" ∷ unitInterval "negative" ∷
   between (columnValue "benefit" ∷ number "-1" ∷ number "1" ∷ []) ∷ unitInterval "benefit_weight" ∷
   lessEqual (add (columnValue "positive" ∷ columnValue "negative" ∷ []) ∷ number "1.000000000000001" ∷ []) ∷
   lessEqual (absolute (columnValue "benefit" ∷ []) ∷ columnValue "benefit_weight" ∷ []) ∷ [])

itemOwners : Table
itemOwners = table "mimir_learning_item_owners"
  (required "item_id" uuid ∷ required "experience_id" uuid ∷ required "source_ref" text ∷ required "actor" text ∷ [])
  ("item_id" ∷ []) [] (experienceFK ∷ []) []

-- A historical row has no local key. PostgreSQL's normal nullable UNIQUE
-- behavior permits those rows; non-null keys are unique within an experience.
-- postgresUUID names the trusted database default, not an Agda UUID generator.
localKeyValid : Expr
localKeyValid = either
  (isNull (columnValue "item_key" ∷ []) ∷
   less (number "0" ∷ charLength (trimSpaces (columnValue "item_key" ∷ []) ∷ []) ∷ []) ∷ [])

allocatedItemOwners : Table
allocatedItemOwners = table "mimir_learning_item_owners"
  (column "item_id" uuid false postgresUUID ∷ required "experience_id" uuid ∷
   required "source_ref" text ∷ required "actor" text ∷ optional "item_key" text ∷ [])
  ("item_id" ∷ []) (("experience_id" ∷ "item_key" ∷ []) ∷ []) (experienceFK ∷ []) (localKeyValid ∷ [])

-- Label creation catches all PostgreSQL exceptions in the existing SQL; that
-- native behavior is explicit and must not be confused with a label-exists proof.
data DDL : Set where
  ensureCurrentDatabaseGraph : DDL
  tryVertexLabel tryEdgeLabel : String → DDL
  setDatabaseSearchPath : List String → DDL
  createIfAbsent create : Table → DDL
  addNullableColumn : String → Column → DDL
  createIndex : Index → DDL
  backfillMissingAlpha0 : List (String × Expr) → DDL
  backfillHistoricalItemOwners : List (String × String) → DDL
  setColumnDefault : String → String → Default → DDL
  addUniqueConstraint : String → String → List String → DDL
  addCheckConstraint : String → String → Expr → DDL
  notifyExperienceChanges : String → DDL
  notifyRepairCaseChanges : String → DDL
  deriveVerifiedDimensions : String → DDL
  trackReviewRetirements : String → DDL
  projectBeliefVersions : String → DDL
  normalizeEvidence stageProposals allowProcedureReinforcement : DDL

kappa alpha beta : Expr
kappa = add (number "2.0" ∷ multiply (columnValue "confidence" ∷ number "198.0" ∷ []) ∷ [])
alpha = multiply (columnValue "probability" ∷ kappa ∷ [])
beta = multiply (subtract (number "1.0" ∷ columnValue "probability" ∷ []) ∷ kappa ∷ [])

body : Migration → List DDL
body initial = ensureCurrentDatabaseGraph ∷ tryVertexLabel "Belief" ∷ tryVertexLabel "Pattern" ∷
  tryVertexLabel "DocumentChunk" ∷ tryEdgeLabel "SUPPORTS" ∷ tryEdgeLabel "DEFEATS" ∷
  tryEdgeLabel "CAUSES" ∷ tryEdgeLabel "CONTRADICTS" ∷ tryEdgeLabel "CONTAINS" ∷ createIfAbsent chunkVectors ∷ []
body searchPath = setDatabaseSearchPath ("ag_catalog" ∷ "$user" ∷ "public" ∷ []) ∷ []
body embeddingTable = createIfAbsent beliefVectors ∷ []
body evidenceEdges = tryEdgeLabel "GROUNDS" ∷ []
body betaBeliefs = backfillMissingAlpha0 (("alpha0" , alpha) ∷ ("beta0" , beta) ∷
  ("alpha" , alpha) ∷ ("beta" , beta) ∷ []) ∷ []
body learning = create experiences ∷ create experienceVersions ∷ create reviewVersions ∷
  createIndex (index "mimir_pending_reviews" "mimir_experiences" ("updated_at" ∷ "id" ∷ [])
    (just (less (columnValue "reviewed_revision" ∷ columnValue "revision" ∷ [])))) ∷ []
body candidates = addNullableColumn "mimir_review_versions" (optional "request" jsonb) ∷ create reviewCandidates ∷
  createIndex (index "mimir_review_candidates_node" "mimir_review_candidates" ("node_id" ∷ []) nothing) ∷ []
body assessment = create assessments ∷
  createIndex (index "mimir_assessment_lookup" "mimir_assessment_contributions" ("belief_id" ∷ "scope" ∷ "rubric" ∷ []) nothing) ∷ []
body owners = create itemOwners ∷ []
body allocation =
  backfillHistoricalItemOwners (("mimir_experience_versions" , "learning_items") ∷
    ("mimir_review_versions" , "extracted_items") ∷ []) ∷
  setColumnDefault "mimir_learning_item_owners" "item_id" postgresUUID ∷
  addNullableColumn "mimir_learning_item_owners" (optional "item_key" text) ∷
  addUniqueConstraint "mimir_learning_item_owners" "mimir_learning_item_local_key"
    ("experience_id" ∷ "item_key" ∷ []) ∷
  addCheckConstraint "mimir_learning_item_owners" "mimir_learning_item_key_nonempty" localKeyValid ∷ []
body workEvents = notifyExperienceChanges "mimir_review_work" ∷ []
body experienceAllocation = setColumnDefault "mimir_experiences" "id" postgresUUID ∷ []
body reviewTranscripts =
  create (table "mimir_failed_review_transcripts"
    (column "id" uuid false postgresUUID ∷ required "attempt_key" text ∷ required "experience_id" uuid ∷
     required "source_revision" bigint ∷ required "transcript" jsonb ∷ column "created_at" timestamp false now ∷ [])
    ("id" ∷ []) (("attempt_key" ∷ []) ∷ [])
    (references ("experience_id" ∷ "source_revision" ∷ []) "mimir_experience_versions"
      ("experience_id" ∷ "revision" ∷ []) cascade ∷ []) []) ∷
  createIndex (index "mimir_failed_review_transcripts_source" "mimir_failed_review_transcripts"
    ("experience_id" ∷ "source_revision" ∷ []) nothing) ∷ []

body embeddingReceipts =
  addNullableColumn "public.belief_embeddings" (optional "encoder_revision" text) ∷
  addNullableColumn "public.belief_embeddings" (optional "input_digest" text) ∷
  addNullableColumn "public.belief_embeddings" (optional "output_digest" text) ∷
  []
body procedureReinforcement = allowProcedureReinforcement ∷ []
body structuredLearning = stageProposals ∷ []
body evidenceOnly = normalizeEvidence ∷ []
body searchProjection =
  trackReviewRetirements "public.mimir_retirements" ∷
  deriveVerifiedDimensions "public.belief_embeddings" ∷
  projectBeliefVersions "public.mimir_search" ∷ []
body repairCases =
  create (table "mimir_review_repair_cases"
    (required "experience_id" uuid ∷ required "source_revision" bigint ∷ required "remedy" jsonb ∷ [])
    ("experience_id" ∷ "source_revision" ∷ []) []
    (references ("experience_id" ∷ "source_revision" ∷ []) "mimir_experience_versions"
      ("experience_id" ∷ "revision" ∷ []) cascade ∷ []) []) ∷
  notifyRepairCaseChanges "mimir_review_work" ∷ []

-- PostgreSQL supplies the decoded historical rows and execution order. The
-- application's data rule is insert-missing-only, linked to its general laws.
```

Backfilling a missing owner is different from deciding that an existing owner was
wrong. `ownerDataPreservesExisting` and `existingPriorUntouched` give a caller a
reason to trust an existing association across the backfill. They do not establish
that a live SQL server executed those statements.

```agda
data OwnerDataEffect : DDL → List Historical.Row → Owners.Registry → Owners.Registry → Set where
  importedHistory : ∀ sources rows before → OwnerDataEffect (backfillHistoricalItemOwners sources)
    rows before (Historical.backfill rows before)

ownerDataPreservesExisting : ∀ operation rows before after identity old →
  OwnerDataEffect operation rows before after → before identity ≡ Data.Maybe.just old →
  after identity ≡ Data.Maybe.just old
ownerDataPreservesExisting .(backfillHistoricalItemOwners sources) rows before
  .(Historical.backfill rows before) identity old (importedHistory sources .rows .before) =
  Historical.existingOwnersPreserved rows before identity old

-- Backfill guards only alpha0. Already migrated vertices are untouched even
-- if another field is absent; the specification does not silently repair data.
module Backfill (Scalar : Set) (evaluate : Expr → (String → Maybe Scalar) → Maybe Scalar) where
  Row = String → Maybe Scalar
  assignment : Row → List (String × Maybe Scalar)
  assignment row with row "alpha0"
  ... | just value = []
  ... | nothing = map (λ { (name , expression) → name , evaluate expression row })
      (("alpha0" , alpha) ∷ ("beta0" , beta) ∷ ("alpha" , alpha) ∷ ("beta" , beta) ∷ [])

  existingPriorUntouched : ∀ row value → row "alpha0" ≡ just value → assignment row ≡ []
  existingPriorUntouched row value present rewrite present = refl
```

## Keep evidence in its original order

A historical entry can contain a list of labels pointing to parallel records.
Replace those labels by the corresponding text, keeping every position. When
the evidence already contains text, leave it alone. Never delete an experience.
Discard empty review rows while preserving the revision counters. Otherwise the
watcher would repeatedly schedule the same work.

```agda
module EvidenceMigration (Text : Set) where
  normalize : List Text → List Text → List Text
  normalize evidence [] = evidence
  normalize _ (first ∷ rest) = first ∷ rest

  plainPreserved : ∀ evidence → normalize evidence [] ≡ evidence
  plainPreserved _ = refl

  orderPreserved : ∀ evidence first rest → normalize evidence (first ∷ rest) ≡ first ∷ rest
  orderPreserved _ _ _ = refl
```
