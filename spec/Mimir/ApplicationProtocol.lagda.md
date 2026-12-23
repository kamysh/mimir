# What must every application operation provide before execution?

Dispatch from the requested action to its complete sequence of effects. A
document lookup cannot enter the index replacement sequence simply because both
use the same project and text.

A request to update a belief must establish a valid operation and
its recovery behavior before execution.

Direct dispatch avoids an extra model step but leaves failures
without a defined outcome.

## Learning handshake

The service and its client speak contract version 4 and assessment model 1.
The contract includes assigned item identities. Advertising version 3 would
cause a client expecting this contract to refuse startup. Keeping the model
version separate allows a protocol change without changing old scores.

Imagine adding a “correct belief” operation by translating a command straight into a
database update. Even with valid arguments that shortcut would omit what happens if
preparation stops, whether the write is admissible and what a retry may observe.
This module makes a new operation answer those questions together. Start with
`Environment` to identify facts supplied by the outside world, including clocks,
ordering and numerical operations.

```agda
{-# OPTIONS --safe #-}
-- Concrete dispatch for every public application request. Subprotocols retain
-- their typed effects, failures and commit receipts. Retrieval is a transition
-- system because concurrent data can grow; no arbitrary traversal fuel is used.
module Mimir.ApplicationProtocol where

import Mimir.DatabaseAdvisoryLock as SharedLock

open import Data.Bool using (Bool; true; false)
open import Data.Float.Base using (Float)
open import Data.Integer using (ℤ)
open import Data.List using (List; []; _∷_; map; filterᵇ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (Σ; _×_; _,_; proj₁)
import Data.String
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (does; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Mimir.Text using (Text; nonblank)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Mimir.Binary64 using (Number)
import Mimir.ApplicationFloat as Numeric
import Mimir.GraphNumerics as GraphNumerics
import Mimir.PublicRequest as Public
import Mimir.GraphMutationProtocol as Mutation
import Mimir.BeliefEmbedding as BeliefEmbedding
import Mimir.GraphReadProtocol as Read
import Mimir.GraphRecords as Records
import Mimir.GraphWrites as Writes
import Mimir.ReviewSchema as Relations
import Mimir.LearningRecompute as Recompute
import Mimir.PosteriorComputation as Posterior
import Mimir.GraphDeletion as Deletion
import Mimir.ProjectDeletion as Project
import Mimir.InferenceProtocol as Inference
import Mimir.GroundingPublication as Ground
import Mimir.EvidenceRead as Evidence
import Mimir.DocumentLoading as Documents
import Mimir.DocumentStore as DocumentStore
import Mimir.DocumentQuery as DocumentQuery
import Mimir.RetrievalProtocol as Retrieval
import Mimir.RetrievalRanking as Ranking
import Mimir.LearningContextProtocol as Context
import Mimir.LearningOperations as Learning
import Mimir.LearningStore as LearningStore
import Mimir.ReviewObservation as Observation
import Mimir.LearningQueryProtocol as Query
import Mimir.ExperienceRead as ExperienceRead
import Mimir.AssessmentRead as AssessmentRead
import Mimir.IndependentProvenance as Origin
import Mimir.Validation as Validation
import Mimir.LearningCandidates as Candidates
import Mimir.LearningCapabilities as Capabilities
import Mimir.CandidateGraph as Graph
import Mimir.McpEnvelope as Envelope
import Mimir.StructuredValue as JSON
import Mimir.ApplicationStore as Store
import Mimir.Effects as Effects
import Mimir.DatabaseTransaction as DB
import Mimir.Recovery as Recovery
import Mimir.ReviewBeliefPreparation as ReviewMaterial
import Mimir.Reembedding as Reembedding
import Mimir.Purpose as App
import Mimir.IndexAudit as Audit

import Mimir.GraphPaths as Paths
import Mimir.PublicEncoding as Encoding
import Mimir.LearningHistoryWire as Raw
import Mimir.LearningHistory as History
import Mimir.ExperienceSchema as X
import Mimir.ReviewLedger as Ledger
import Mimir.CandidateProvenance as Provenance
import Data.Integer as Int
open import Mimir.SourceReview using (_≟Text_)
import Mimir.ReviewEdges as Links
import Mimir.ReviewPreparationPublication as Publication
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Product using (proj₂)
import Data.Float.Base as F
import Data.Char as Char
import Data.Nat as Nat
import Data.Bool as B

```

## Which ordering decisions belong to Mimir?

Two equal scores may exchange places in a database distance sort. A
more distant document cannot displace a nearer one. Both searches use
cosine distance on the stored embedding and the query, excluding unusable
vectors. The library supplies floating operations. Here the scalar formula
states which quantity to rank, without proving the library's arithmetic.
Ordering scope and rubric by Unicode scalar value gives a stable result
across database locales. For example uppercase A precedes lowercase a.

```agda
dot : Store.Vector → Store.Vector → Float
dot xs ys = Data.List.foldl F._+_ 0.0 (Data.List.zipWith F._*_ xs ys)

documentDistance : DocumentQuery.Distance
documentDistance x y = 1.0 F.- ((dot x y) F.÷ F.sqrt ((dot x x) F.* (dot y y)))

databaseTextBefore : Text → Text → Bool
databaseTextBefore [] [] = false
databaseTextBefore [] (_ ∷ _) = true
databaseTextBefore (_ ∷ _) [] = false
databaseTextBefore (x ∷ xs) (y ∷ ys) with Char.toℕ x Nat.≡ᵇ Char.toℕ y
... | true = databaseTextBefore xs ys
... | false = Char.toℕ x Nat.<ᵇ Char.toℕ y

record Environment : Set where
  field
    database dimension : ℕ
    -- Attested inference history is external evidence, fixed before a read.
    encoder : App.Model
    width : App.Model.dimension encoder ≡ dimension
    receipts : Store.World → List App.Receipt
    embeddingsEnabled : Bool
    retirementGraceHours : Maybe Float
    -- RetrievalRanking fixes the score arithmetic for every environment.
    unicode : Ranking.Unicode
    storedFormatting : Encoding.Formatting
    now : ℤ
    candidateClock : Candidates.Candidate → ℤ
    -- Identities are supplied by PostgreSQL. The index selects a chunk's
    -- supplied identity; it is not itself an identity or an ordering of UUIDs.
    candidateIdentity : Candidates.Candidate → UUID
    chunkIdentity : ℕ → UUID
    calculation : Posterior.Calculation

module Run (environment : Environment) where
  open Environment environment

  snapshot : Store.World → App.Snapshot
  snapshot w = record { store = w ; encoder = encoder ; receipts = receipts w }

  module Delete = Deletion.Operation database calculation
  module Sweep = Delete.Batch
  module RelationRecovery (command : Mutation.Statement) = Mutation.StatementRecovery command
  module DefeatRecovery (from to : UUID) (weight : Number) = Mutation.DefeatRecovery from to weight
  module DeleteRecovery (kind : Deletion.Kind) (id : UUID) = Delete.T.RecoveryPlan (Delete.delete kind id)
  module Forget = Project.Operation database calculation
  module Standalone (project : Text) = Project.Standalone database calculation project
  module Grounding = Ground.Operation database calculation
  module GroundRecovery (request : Ground.Request) = Grounding.T.RecoveryPlan (Grounding.plan request)
  module Document = Documents.Operations database dimension calculation
  module DocumentClearRecovery (path : Text) = Document.ClearRecovery path
  module DocumentReplaceRecovery (path : Text) (chunks : List DocumentStore.Chunk) (vectors : List Store.Vector) =
    Document.ReplaceRecovery path chunks vectors
  module Learn (q : Learning.Request) = Learning.Protocol database q candidateClock now candidateIdentity calculation
    using (Outcome; PreparationEffect; PreparationReply; PreparationResult;
      invalidPreparation; invalidRequest; transacted; transactionPrepared; prepare; stage;
      module Stage; module T)
  module Retrieve = Retrieval.Run unicode
  module LearningContext = Context.Run unicode databaseTextBefore
  module Reembed (ids : List UUID) (material : Reembedding.PreparedVectors ids) = Reembedding.Operation ids material

  data ReviewMaterialReply : Set where
    materialNeedsInput : Text → Text → ReviewMaterialReply
    materialReady : List ReviewMaterial.Material → ReviewMaterialReply

```

Results distinguish information a caller can use from failures it can act on. The
following publication records ask a stronger question than whether an identifier was
returned. Which prepared proposal and supporting data justify reporting a new
object? The distinction matters when a provider succeeds and the later transaction
fails.

```agda
  data Result : Set where
    mutated : Mutation.Result → Result
    readResult : Read.Result → Result
    deleted : Delete.T.Outcome → Result
    forgotten : Forget.Result → Result
    inferred : Inference.Result → Result
    swept : Sweep.S.Outcome → Result
    grounded : Grounding.T.Outcome → Result
    invalidGrounding : Result
    evidenceResult : Text ⊎ List Evidence.Reference → Result
    relevantResult : Retrieval.Report Graph.BeliefValues → Result
    groundedResult : Text ⊎ Retrieval.Report Evidence.Grounded → Result
    documentResult : Document.Result → Result
    documentQueryResult : DocumentQuery.Result → Result
    learned : (q : Learning.Request) → Learn.Outcome q → Result
    learningQueryResult : Query.Result → Result
    contextResult : Context.Output → Result
    reembeddingResult : Reembedding.Result → Result
    capabilitiesResult : Capabilities.Capabilities → Result
    failed : Text → Result
    needsDecision : Text → Text → Result
    invalidRequestIdentity : Result
    invalidContext invalidAssessment : Result

```

## What a publication can change

Publishing a pattern starts its activation counter at zero. It cannot
remove a document, even if a later lookup would still find the pattern.
A belief also needs its vector and its single evidence link. The equalities
below describe the whole committed store. An independent belief retains
its declared document or user instruction. The passage alone cannot
identify that origin. Checking just the inserted row would miss a lost
sibling. Concurrent commits belong to separate steps.

```agda
  record PatternPublished (situation approach : Text) (success : Float) (project : Maybe Text)
    (patternValue : Graph.PatternValues) (before after : Store.World) : Set where
    field
      initialActivations : Graph.PatternValues.activationCount patternValue ≡ 0
      exactInsertion : after ≡ Store.insertNode (Graph.patternNode patternValue) before
      patternWasAbsent : Records.getPattern (Graph.PatternValues.identity patternValue) (Store.patterns (Store.nodes before)) ≡ nothing
      patternStored : Records.getPattern (Graph.PatternValues.identity patternValue) (Store.patterns (Store.nodes after)) ≡ just patternValue
      situationMatches : Graph.PatternValues.situation patternValue ≡ situation
      approachMatches : Graph.PatternValues.approach patternValue ≡ approach
      projectMatches : Graph.PatternValues.project patternValue ≡ project
      successMatches : Graph.PatternValues.successRate patternValue ≡ success

  patternPreservesDocuments : ∀ {situation approach success project value before after} →
    PatternPublished situation approach success project value before after →
    Store.World.chunks after ≡ Store.World.chunks before
  patternPreservesDocuments witness = cong Store.World.chunks (PatternPublished.exactInsertion witness)

  basisText : Origin.Basis → Text
  basisText Origin.document = Data.String.toList "document"
  basisText Origin.userInstruction = Data.String.toList "user_instruction"

  insertWithOrigin : Graph.BeliefValues → Maybe Origin.Provenance → Store.World → Store.World
  insertWithOrigin b nothing w = Store.insertNode (Graph.beliefNode b) w
  insertWithOrigin b (just (Origin.provenance basis reference)) w = record inserted
    { learning = record learn { independentOrigins =
        (Graph.BeliefValues.identity b , Origin.stored (just (basisText basis)) (just reference)) ∷
        LearningStore.World.independentOrigins learn } }
    where
    inserted = Store.insertNode (Graph.beliefNode b) w
    learn = Store.World.learning inserted

  record BeliefPublished (proposal : BeliefEmbedding.Draft)
    (material : BeliefEmbedding.Prepared) (belief : Graph.BeliefValues)
    (before after : Store.World) : Set where
    field
      exactPublication : after ≡ record (insertWithOrigin belief (BeliefEmbedding.Draft.origin proposal) before)
        { beliefVectors = (Graph.BeliefValues.identity belief , BeliefEmbedding.vector material) ∷ Store.World.beliefVectors before
        ; grounds = Store.ground (BeliefEmbedding.Draft.supportingPassageID proposal)
            (Graph.BeliefValues.identity belief) 0.0 ∷ Store.World.grounds before }
      initialActivation : Graph.BeliefValues.activated belief ≡ Graph.BeliefValues.created belief
      initialPrior : Posterior.beta (Graph.BeliefValues.alpha0 belief) (Graph.BeliefValues.beta0 belief) ≡
        Posterior.prior (Graph.BeliefValues.probability belief) (Graph.BeliefValues.confidence belief)
      initialCounts : Posterior.beta (Graph.BeliefValues.alpha belief) (Graph.BeliefValues.beta belief) ≡
        Posterior.beta (Graph.BeliefValues.alpha0 belief) (Graph.BeliefValues.beta0 belief)
      passageNotBlank : nonblank (DocumentStore.Chunk.content (BeliefEmbedding.Prepared.supportingPassage material)) ≡ true
      passageEmbedded : Σ Store.Vector (λ vector →
        (DocumentStore.Chunk.identity (BeliefEmbedding.Prepared.supportingPassage material) , vector) ∈ Store.World.chunkVectors before)
      compatibleProjects : ∀ left right →
        DocumentStore.Chunk.project (BeliefEmbedding.Prepared.supportingPassage material) ≡ just left →
        Graph.BeliefValues.project belief ≡ just right → left ≡ right
      supportWasIndexed : BeliefEmbedding.Prepared.supportingPassage material ∈ Store.World.chunks before
      selectedSupportMatches : DocumentStore.Chunk.identity (BeliefEmbedding.Prepared.supportingPassage material) ≡
        BeliefEmbedding.Draft.supportingPassageID proposal
      supportRetained : BeliefEmbedding.Prepared.supportingPassage material ∈ Store.World.chunks after
      beliefWasAbsent : Ranking.lookup (Graph.BeliefValues.identity belief) (Store.beliefs before) ≡ nothing
      beliefStored : Ranking.lookup (Graph.BeliefValues.identity belief) (Store.beliefs after) ≡ just belief
      vectorStored : (Graph.BeliefValues.identity belief , BeliefEmbedding.vector material) ∈ Store.World.beliefVectors after
      -- The new belief starts with exactly one source link and no evidence mass.
      sourceStored :
        filterᵇ (λ source → does (Graph.BeliefValues.identity belief ≟UUID Store.Ground.belief source))
          (Store.World.grounds after) ≡
        (Store.ground (BeliefEmbedding.Draft.supportingPassageID proposal)
          (Graph.BeliefValues.identity belief) 0.0 ∷ [])
      contentMatches : Graph.BeliefValues.content belief ≡ BeliefEmbedding.Draft.content proposal
      projectMatches : Graph.BeliefValues.project belief ≡ BeliefEmbedding.Draft.project proposal
      memoryMatches : Graph.BeliefValues.memory belief ≡ BeliefEmbedding.Draft.memory proposal
      probabilityMatches : Graph.BeliefValues.probability belief ≡ BeliefEmbedding.Draft.probability proposal
      confidenceMatches : Graph.BeliefValues.confidence belief ≡ BeliefEmbedding.Draft.confidence proposal

  -- Capability discovery is a pure operation: no store effect is issued and
  -- its retry leaves the observable world unchanged.
  capabilitySucceeded : Result → Set
  capabilitySucceeded result = result ≡ capabilitiesResult (Capabilities.capabilities 5 1 true true true true)
  module Capability = Recovery Store.World ⊥ Result (λ _ → ⊤)
    (λ ()) (λ _ ()) (λ before after → before ≡ after)
    (λ _ _ → Store.World) (λ _ _ world → world) (λ _ world → world) capabilitySucceeded (λ _ → ⊤)
  module CapabilityProof = Capability.Pure
    (λ (_ : ⊤) → capabilitiesResult (Capabilities.capabilities 5 1 true true true true))
  capabilityOperation : Capability.Recoverable ⊤
  capabilityOperation = CapabilityProof.pure

  readSucceeded : Read.Result → Set
  readSucceeded (Read.failed _) = ⊥
  readSucceeded Read.invalidPage = ⊥
  readSucceeded Read.missingBelief = ⊥
  readSucceeded Read.invalidProvenance = ⊥
  readSucceeded _ = ⊤

```

## Which observations can a read return?

The same snapshot fixes every successful count and selected row.
A contradiction contributes its two directed edges. Counting it once
would confuse a graph statistic with the number of logical disputes.
A failed statement has no successful payload. An embedding response is
external. The set of rows ranked against that response comes from the
store. In particular a row cannot earn two reciprocal ranks because a
backend repeated its identifier.

For a scoped search a hop must stay in the visible graph. An unscoped
search can cross a hidden intermediate node, so it reads the full set
of propagation links and applies result visibility separately. Restricting
the traversal to returnable rows would lose reachable beliefs.

```agda
  activeRows : Store.World → List Relations.Review
  activeRows w = Recompute.activeReviewsScoped nothing (LearningStore.identities view)
    (Publication.World.ledger (LearningStore.World.publication view))
    where view = Store.learningView w

  propagates : Links.Edge → Bool
  propagates e with Links.Edge.relation e
  ... | Relations.contradicts = false
  ... | _ = true

  linkPairs : Store.World → List (UUID × UUID)
  linkPairs w = map (λ e → Links.Edge.from e , Links.Edge.to e)
    (filterᵇ propagates (Store.edges w))

  countKind : Relations.Relation → Store.World → JSON.Value
  countKind k w = JSON.unsigned (Data.List.length (filterᵇ
    (λ e → Relations.relationCode (Links.Edge.relation e) Nat.≡ᵇ Relations.relationCode k) (Store.edges w)))

  statistics : Store.World → JSON.Value
  statistics w = JSON.object
    ((Data.String.toList "beliefs" , JSON.unsigned (Data.List.length (Store.beliefs w))) ∷
     (Data.String.toList "patterns" , JSON.unsigned (Data.List.length (Store.patterns (Store.nodes w)))) ∷
     (Data.String.toList "supports" , countKind Relations.supports w) ∷
     (Data.String.toList "defeats" , countKind Relations.defeats w) ∷
     (Data.String.toList "causes" , countKind Relations.causes w) ∷
     (Data.String.toList "contradicts" , countKind Relations.contradicts w) ∷ [])

  graphObserved : Store.World → (e : Read.Effect) → Read.Reply e → Set
  graphObserved w Read.statistics (inj₂ v) = v ≡ statistics w
  graphObserved w (Read.select _ _) (inj₂ v) = v ≡ w
  graphObserved _ _ _ = ⊤

  statisticsAgree : ∀ w v u → graphObserved w Read.statistics (inj₂ v) →
    graphObserved w Read.statistics (inj₂ u) → v ≡ u
  statisticsAgree w v u left right = trans left (sym right)

```

A history row belongs to its own source revision. For example an edit
can make yesterday's review disappear from the current view without
removing it from history. Build both views from the same version ledger.
Use the stored timestamps and the applied review, including its resolved
identifiers. The JSON encoder here is a trusted representation boundary.

```agda
  module Stored = Encoding.Encode storedFormatting

  sourceRow : LearningStore.SourceVersion → Raw.Row
  sourceRow v = Raw.row (X.Experience.identity payload) revision revision
    (LearningStore.SourceVersion.createdAt v) (Stored.experience payload)
    where
    payload = LearningStore.SourceVersion.payload v
    revision = Int.+ LearningStore.SourceVersion.revision v

  header : ExperienceRead.Row → Raw.Head
  header r = Raw.head (ExperienceRead.identity r) (Observation.Snapshot.revision snap)
    (Observation.Snapshot.reviewRevision snap) (Observation.Snapshot.reviewedRevision snap)
    where snap = ExperienceRead.Row.snapshot r

  historyDB : Store.World → Raw.Database
  historyDB w = record
    { heads = map header (LearningStore.World.current learn)
    ; sourceRows = map sourceRow (LearningStore.World.sources learn)
    ; reviewRows = Data.List.concatMap versions (LearningStore.identities learn) }
    where
    learn = Store.learningView w
    ledger = Publication.World.ledger (LearningStore.World.publication learn)
    render : UUID → Ledger.Version → List Raw.Row
    render id v with LearningStore.timestamp id (Ledger.Version.revision v) (LearningStore.World.reviewTimes learn)
    ... | nothing = []
    ... | just time = Raw.row id (Int.+ Ledger.Version.revision v) (Int.+ Ledger.Version.source v)
      time (Stored.review (Ledger.Version.applied v)) ∷ []
    versions : UUID → List Raw.Row
    versions id = Data.List.concatMap (render id) (Ledger.World.histories ledger id)

  historySlice : UUID → List Raw.Row → List Raw.Row
  historySlice id = filterᵇ (λ row → does (id ≟UUID Raw.Row.experience row))

  queryObserved : Store.World → (e : Query.Effect) → Query.Reply e → Set
  queryObserved w (Query.select _ _) (inj₂ v) = v ≡ Store.learningView w
  queryObserved w (Query.readReviewHeader id) (inj₂ v) = v ≡ Raw.readCurrent id (historyDB w)
  queryObserved w (Query.readHistory id) (inj₂ returnedRows) =
    (History.Rows.sources returnedRows ↭ historySlice id (Raw.Database.sourceRows (historyDB w))) ×
    (History.Rows.reviews returnedRows ↭ historySlice id (Raw.Database.reviewRows (historyDB w)))
  queryObserved _ _ _ = ⊤

  scopedLinks : Store.World → Maybe Text → Relations.Relation → List (UUID × UUID)
  scopedLinks w scope kind = map (λ e → Links.Edge.from e , Links.Edge.to e)
    (filterᵇ matches (Store.edges w))
    where
    ids = map Graph.BeliefValues.identity (Records.listBeliefs scope nothing (Store.beliefs w))
    matches : Links.Edge → Bool
    matches e = (Relations.relationCode (Links.Edge.relation e) Nat.≡ᵇ Relations.relationCode kind) B.∧
      Ranking.member (Links.Edge.from e) ids B.∧ Ranking.member (Links.Edge.to e) ids

  inferenceObserved : Store.World → (e : Inference.ReadEffect) → Inference.ReadReply e → Set
  inferenceObserved w (Inference.getBelief id , _) (inj₂ v) = v ≡ Ranking.lookup id (Store.beliefs w)
  inferenceObserved w (Inference.descendants id true , _) (inj₂ rows) =
    Paths.Returned (Paths.causalDownstream id) (Store.beliefs w) (Store.edges w) rows
  inferenceObserved w (Inference.descendants id false , _) (inj₂ rows) =
    Paths.Returned (Paths.allDownstream id) (Store.beliefs w) (Store.edges w) rows
  inferenceObserved w (Inference.activeReviews , _) (inj₂ rows) = rows ↭ activeRows w
  inferenceObserved w (Inference.groundingMasses , _) (inj₂ rows) = rows ↭ Store.groundingMasses w
  inferenceObserved w (Inference.listBeliefs scope , _) (inj₂ rows) =
    rows ↭ Records.listBeliefs scope nothing (Store.beliefs w)
  inferenceObserved w (Inference.incomingEdges ids , _) (inj₂ rows) =
    (Recompute.prepareEdges ids (filterᵇ propagates (Store.edges w)) ≡ just (map Inference.Incoming.edge rows)) ×
    (∀ row → row ∈ rows → Σ Graph.BeliefValues (λ b → b ∈ Store.beliefs w ×
      Graph.BeliefValues.identity b ≡ Posterior.Edge.source (Inference.Incoming.edge row) ×
      Graph.BeliefValues.probability b ≡ Inference.Incoming.sourceMean row))
  inferenceObserved w (Inference.contradictionPairs scope , _) (inj₂ rows) =
    rows ↭ scopedLinks w scope Relations.contradicts
  inferenceObserved w (Inference.defeatTimes scope , _) (inj₂ rows) =
    map (λ e → GraphNumerics.Defeat.source e , GraphNumerics.Defeat.target e) rows ↭
      scopedLinks w scope Relations.defeats
  inferenceObserved _ _ _ = ⊤

  RankedVector = UUID × Store.Vector

  inOrder : Store.Vector → List RankedVector → Bool
  inOrder q [] = true
  inOrder q (_ ∷ []) = true
  inOrder q ((id , x) ∷ rest@((other , y) ∷ _)) =
    (documentDistance q x F.≤ᵇ documentDistance q y) B.∧ inOrder q rest

  -- The world of the answer is fixed. Only a preflight that actually
  -- requires embedding may observe an earlier committed world. The pair
  -- of initial reads must still agree with one another.
  overlayAt : Store.World → List UUID → Set
  overlayAt w ids = Ranking.unique ids ↭ Ranking.unique (Data.List.concatMap Relations.Review.superseded (activeRows w))

  preflightWorld : Store.World → Store.World → Retrieval.State → Set
  preflightWorld final earlier (Retrieval.embedding _) = ⊤
  preflightWorld final earlier _ = earlier ≡ final

  retrievalObserved : Store.World → (s : Retrieval.State) → Retrieval.Reply s → Set
  retrievalObserved w (Retrieval.overlay r) (inj₂ ids) = Σ Store.World (λ earlier → overlayAt earlier ids)
  retrievalObserved w (Retrieval.beliefs r ids) (inj₂ rows) =
    Σ Store.World (λ earlier → overlayAt earlier ids ×
      (rows ↭ Records.listBeliefs (Retrieval.Request.project r) nothing (Store.beliefs earlier)) ×
      preflightWorld w earlier (Retrieve.advance (Retrieval.beliefs r ids) (inj₂ rows)))
  retrievalObserved w (Retrieval.refreshOverlay r x) (inj₂ ids) = overlayAt w ids
  retrievalObserved w (Retrieval.refreshRows r x ids) (inj₂ rows) =
    rows ↭ Records.listBeliefs (Retrieval.Request.project r) nothing (Store.beliefs w)
  retrievalObserved w (Retrieval.vectorQuery r retired pool token q) (inj₂ ids) =
    App.Compatible encoder q ×
    Σ (List UUID) (λ good → Σ (List Graph.BeliefValues) (λ bad →
      Audit.Scan (snapshot w) pool good bad × (good ↭ ids) ×
      Σ (List RankedVector) (λ ordered →
        (∀ pair → pair ∈ ordered → pair ∈ Store.World.beliefVectors w) ×
        inOrder q ordered ≡ true × ids ≡ map proj₁ ordered × Ranking.unique ids ≡ ids)))
  retrievalObserved w (Retrieval.closure c id seeds) (inj₂ rows) =
    (∀ pair → pair ∈ rows → pair ∈ linkPairs w) × (∀ pair → pair ∈ linkPairs w → pair ∈ rows)
  retrievalObserved w (Retrieval.neighbors c project id seeds frontier next) (inj₂ rows) =
    Paths.Returned (Paths.directScoped id project) (Store.beliefs w) (Store.edges w) rows
  retrievalObserved _ _ _ = ⊤

```

A pattern with one observed success and no failures has estimate two
thirds. An agent's own claim adds an unknown observation, leaving that
estimate unchanged. Counting claims as successes would allow a procedure
to improve its own ranking. Count only current experiences for the
requested project, then add one virtual success and one virtual failure.

A page of five procedures can have hundreds of matches. Reading the
experience history separately for each match repeats the same work. A
cutoff before counting can discard the best of six equally relevant
procedures. Instead, read current project outcomes as one group per
procedure and obtain provenance for matching identities in one more
read, all in the retrieval snapshot. A queued replacement contributes
nothing until it is current and available. Global procedures use only
the requested project's observations. A missing group has zero counts.

The reference filters the current observations for each identity.
`groupUses` distributes those same observations by identity in one fold.
The lists describe contributions, so the database can count each outcome
within its group without returning individual observations. A group
lookup never chooses the next procedure. Walking the original metadata
list keeps ties in encounter order even if the database returns groups
in a different order. The proof includes provenance, the estimate and
the final page for every possible encounter order and limit.

```agda
  currentUses : Store.World → List X.Experience
  currentUses w = map (λ r → Observation.Snapshot.experience (ExperienceRead.Row.snapshot r))
    (LearningStore.World.current (Store.learningView w))

  belongs : Text → UUID → X.Experience → Bool
  belongs project id e with X.Experience.patternID e
  ... | nothing = false
  ... | just key = does (id ≟UUID key) B.∧ does (project ≟Text X.Experience.project e)

  referenceUses : Text → List X.Experience → UUID → List X.Outcome
  referenceUses project es id = map X.Experience.outcome (filterᵇ (belongs project id) es)

  addUse : UUID → X.Outcome → (UUID → List X.Outcome) → UUID → List X.Outcome
  addUse key value groups id with id ≟UUID key
  ... | yes _ = value ∷ groups id
  ... | no _ = groups id

  groupUses : Text → List X.Experience → UUID → List X.Outcome
  groupUses project [] = λ _ → []
  groupUses project (e ∷ es) with X.Experience.patternID e
  ... | nothing = groupUses project es
  ... | just key with project ≟Text X.Experience.project e
  ...   | no _ = groupUses project es
  ...   | yes _ = addUse key (X.Experience.outcome e) (groupUses project es)

  sameUses : ∀ project es id → groupUses project es id ≡ referenceUses project es id
  sameUses project [] id = refl
  sameUses project (e ∷ es) id with X.Experience.patternID e
  ... | nothing = sameUses project es id
  ... | just key with project ≟Text X.Experience.project e
  ...   | no _ with id ≟UUID key
  ...     | no _ = sameUses project es id
  ...     | yes _ = sameUses project es id
  sameUses project (e ∷ es) id | just key | yes _ with id ≟UUID key
  ...     | no _ = sameUses project es id
  ...     | yes _ = cong (X.Experience.outcome e ∷_) (sameUses project es id)

  observeUses : Store.World → Graph.PatternValues → List X.Outcome → Context.PatternObservation
  observeUses w p outcomes = Context.observedPattern p good bad unsure
    ((1.0 F.+ F.fromℕ good) F.÷ ((2.0 F.+ F.fromℕ good) F.+ F.fromℕ bad))
    (Provenance.get (Graph.PatternValues.identity p) (Store.learningView w))
    where
    good = Data.List.length (filterᵇ (λ { X.success → true ; _ → false }) outcomes)
    bad = Data.List.length (filterᵇ (λ { X.failure → true ; _ → false }) outcomes)
    unsure = Data.List.length (filterᵇ (λ { X.unknown → true ; _ → false }) outcomes)

  observations : Store.World → (UUID → List X.Outcome) → List Graph.PatternValues →
    List Context.PatternObservation
  observations w lookup = map (λ p → observeUses w p (lookup (Graph.PatternValues.identity p)))

  sameObservations : ∀ w project es ps →
    observations w (groupUses project es) ps ≡ observations w (referenceUses project es) ps
  sameObservations w project es [] = refl
  sameObservations w project es (p ∷ ps) = cong₂ _∷_
    (cong (observeUses w p) (sameUses project es (Graph.PatternValues.identity p)))
    (sameObservations w project es ps)

  sameRankedPage : ∀ w r ps →
    Context.selectPatterns unicode r
      (observations w (groupUses (Context.Request.project r) (currentUses w)) ps) ≡
    Context.selectPatterns unicode r
      (observations w (referenceUses (Context.Request.project r) (currentUses w)) ps)
  sameRankedPage w r ps = cong (Context.selectPatterns unicode r)
    (sameObservations w (Context.Request.project r) (currentUses w) ps)

  contextObserved : Store.World → (s : Context.State) → Context.Reply s → Set
  contextObserved w (Context.retrieving _ phase) reply = retrievalObserved w phase reply
  contextObserved w (Context.assessmentGroups _ _ _) (inj₂ view) = view ≡ Store.learningView w
  contextObserved w (Context.patternResults r _) (inj₂ rows) =
    rows ↭ observations w (groupUses (Context.Request.project r) (currentUses w))
      (Records.listPatterns (just (Context.Request.project r)) (Store.patterns (Store.nodes w)))
  contextObserved _ _ _ = ⊤

  module ReadRecovery = Recovery Store.World Read.Effect Read.Result (λ _ → ⊤) Read.Reply
    (λ before effect reply after → (after ≡ before) × graphObserved before effect reply)
    (λ before after → after ≡ before)
    (λ _ _ → Store.World) (λ _ _ world → world)
    (λ _ world → world) readSucceeded (λ _ → ⊤)
  module ReadProof = ReadRecovery.ReadOnly (λ _ _ _ _ same → proj₁ same)
    (λ _ _ same → same) (λ _ _ → refl)
  readOperation : ReadRecovery.Recoverable Read.Request
  readOperation = ReadProof.readOnly Read.start

  querySucceeded : Query.Result → Set
  querySucceeded (Query.failed _) = ⊥
  querySucceeded (Query.invalidRequest _) = ⊥
  querySucceeded (Query.invalidTarget _) = ⊥
  querySucceeded (Query.pendingResult ExperienceRead.invalidLimit) = ⊥
  querySucceeded (Query.scoreResult AssessmentRead.missingScope) = ⊥
  querySucceeded (Query.scoreResult (AssessmentRead.invalidTarget _)) = ⊥
  querySucceeded (Query.assessmentHistoryResult AssessmentRead.invalidPage) = ⊥
  querySucceeded (Query.assessmentHistoryResult AssessmentRead.missingProject) = ⊥
  querySucceeded (Query.assessmentHistoryResult AssessmentRead.invalidStoredHistory) = ⊥
  querySucceeded _ = ⊤
  module QueryRecovery = Recovery Store.World Query.Effect Query.Result (λ _ → ⊤) Query.Reply
    (λ before effect reply after → (after ≡ before) × queryObserved before effect reply)
    (λ before after → after ≡ before)
    (λ _ _ → Store.World) (λ _ _ world → world)
    (λ _ world → world) querySucceeded (λ _ → ⊤)
  module QueryProof = QueryRecovery.ReadOnly (λ _ _ _ _ same → proj₁ same)
    (λ _ _ same → same) (λ _ _ → refl)
  queryOperation : QueryRecovery.Recoverable Query.Request
  queryOperation = QueryProof.readOnly Query.start

  inferenceQuerySucceeded : Inference.Result → Set
  inferenceQuerySucceeded (Inference.projected _ _) = ⊤
  inferenceQuerySucceeded (Inference.pairs _) = ⊤
  inferenceQuerySucceeded _ = ⊥

  module InferenceQueryRecovery = Recovery Store.World Inference.ReadEffect Inference.Result
    (λ _ → ⊤) Inference.ReadReply
    (λ before effect reply after → (after ≡ before) × inferenceObserved before effect reply)
    (λ before after → after ≡ before)
    (λ _ _ → Store.World) (λ _ _ storeValue → storeValue)
    (λ _ storeValue → storeValue) inferenceQuerySucceeded (λ _ → ⊤)
  module InferenceQueryProof = InferenceQueryRecovery.ReadOnly
    (λ _ _ _ _ same → proj₁ same) (λ _ _ same → same) (λ _ _ → refl)
  inferenceQueryOperation : InferenceQueryRecovery.Recoverable Inference.ReadRequest
  inferenceQueryOperation = InferenceQueryProof.readOnly Inference.readStart

  module InferencePreparationRecovery = Recovery Store.World Inference.ReadEffect Inference.Preparation
    (λ _ → ⊤) Inference.ReadReply (λ before effect reply after → (after ≡ before) × inferenceObserved before effect reply)
    (λ before after → after ≡ before) (λ _ _ → Store.World)
    (λ _ _ storeValue → storeValue) (λ _ storeValue → storeValue) (λ _ → ⊤) (λ _ → ⊤)
  module InferencePreparationProof = InferencePreparationRecovery.ReadOnly
    (λ _ _ _ _ same → proj₁ same) (λ _ _ same → same) (λ _ _ → refl)
  inferencePreparationOperation : InferencePreparationRecovery.Recoverable Inference.Request
  inferencePreparationOperation = InferencePreparationProof.readOnly Inference.prepareRequest

  module LearningRecovery (request : Learning.Request) where
    module L = Learn request

    PreparationRead : Store.World → (effect : L.PreparationEffect) → L.PreparationReply effect → Set
    PreparationRead before (L.stage (L.T.read tx , witness)) (inj₂ observed) =
      observed ≡ Store.World.learning before
    PreparationRead before effect reply = ⊤

    PreparationAtomic : Store.World → (effect : L.PreparationEffect) →
      L.PreparationReply effect → Store.World → Set
    PreparationAtomic before effect reply after = (after ≡ before) × PreparationRead before effect reply

    module P = Recovery Store.World L.PreparationEffect L.PreparationResult
      (λ _ → ⊤) L.PreparationReply PreparationAtomic
      (λ before after → after ≡ before) (λ _ _ → Store.World)
      (λ _ _ world → world) (λ _ world → world) (λ _ → ⊤) (λ _ → ⊤)

    module PreparationProof = P.ReadOnly
      (λ _ _ _ _ proof → proj₁ proof) (λ _ _ same → same) (λ _ _ → refl)

    preparation : P.Recoverable ⊤
    preparation = PreparationProof.readOnly (λ _ → L.prepare)

    succeeded : L.Outcome → Set
    succeeded (L.transacted (L.T.applied _)) = ⊤
    succeeded (L.transacted (L.T.replayed _ _)) = ⊤
    succeeded _ = ⊥

    module Commit (tx : L.T.Transaction) (proposed : LearningStore.World)
      (value : Observation.Snapshot) (materials : List ReviewMaterial.Material) where
      proposedStore : Store.World → Store.World
      proposedStore before = record before { learning = proposed }

      intended : Store.World → Store.World
      intended before = ReviewMaterial.publish materials (proposedStore before)

      Atomic : Store.World → ⊤ → L.T.CommitReply → Store.World → Set
      Atomic before tt L.T.committed after =
        ReviewMaterial.Complete before (proposedStore before) materials ×
        DB.Atomic before (intended before) DB.committed after
      Atomic before tt (L.T.aborted detail) after = after ≡ before

      answer : L.T.CommitReply → L.Outcome
      answer reply = L.transacted (L.T.committedOutcome value reply)

      module R = Recovery Store.World ⊤ L.Outcome (λ _ → ⊤) (λ _ → L.T.CommitReply)
        Atomic (λ before after → after ≡ before) (λ _ _ → Store.World)
        (λ _ _ world → world) (λ _ world → world) succeeded (λ _ → ⊤)

      success : (input : ⊤) → ∀ before reply after → Atomic before tt reply after →
        succeeded (answer reply) → (index : ⊤) → after ≡ intended before
      success input before L.T.committed after (prepared , DB.committedAll) proof index = refl
      success input before (L.T.aborted detail) after atomic () index

      unchangedFailure : ∀ before reply after → Atomic before tt reply after →
        ¬ succeeded (answer reply) → after ≡ before
      unchangedFailure before L.T.committed after atomic notSuccessful = ⊥-elim (notSuccessful tt)
      unchangedFailure before (L.T.aborted detail) after same notSuccessful = same

      call : R.FinalCall ⊤
      call = record
        { effect = λ _ → tt ; answer = λ _ → answer
        ; expected = λ _ before _ → intended before
        ; success = success ; failureUnchanged = λ _ → unchangedFailure
        ; crashUnchanged = λ _ _ same → same
        }
      module Certified = R.FinalPublication call
      recovery : R.Recoverable ⊤
      recovery = Certified.finalPublication

      everyNewBeliefPrepared : ∀ before after → Atomic before tt L.T.committed after →
        ∀ belief → belief ∈ Store.beliefs (proposedStore before) →
        Ranking.lookup (Graph.BeliefValues.identity belief) (Store.beliefs before) ≡ nothing →
        Σ BeliefEmbedding.Prepared (λ material →
          ReviewMaterial.vectorRow (Graph.BeliefValues.identity belief , material) ∈ Store.World.beliefVectors after ×
          ReviewMaterial.sourceRow (Graph.BeliefValues.identity belief , material) ∈ Store.World.grounds after)
      everyNewBeliefPrepared before .(intended before) (prepared , DB.committedAll) =
        ReviewMaterial.allNewBeliefsPrepared before (proposedStore before) materials prepared

  -- A failed material preparation still owns a private transaction. The
  -- decision cannot be returned until rollback/release is confirmed.
  module LearningDiscard (q : Learning.Request) (tx : Learn.T.Transaction q)
    (reason guidance : Text) where
    module R = Recovery Store.World ⊤ Result (λ _ → ⊤) (λ _ → Learn.T.Cleanup q)
      (λ before _ _ after → after ≡ before) (λ before after → after ≡ before)
      (λ _ _ → Store.World) (λ _ _ world → world) (λ _ world → world) (λ _ → ⊤) (λ _ → ⊤)
    module Proof = R.ReadOnly (λ _ _ _ _ same → same) (λ _ _ same → same) (λ _ _ → refl)
    program : R.E.Script Result
    program = R.E.ask tt (λ cleanup → R.E.done (needsDecision reason guidance))
    decisionRequiresCleanup : ∀ events result → R.E.Runs program events result →
      Σ (Learn.T.Cleanup q) (λ cleanup → events ≡ ((tt , cleanup) ∷ []) ×
        result ≡ needsDecision reason guidance)
    decisionRequiresCleanup events result (R.E.replied _ _ cleanup (R.E.returned _)) =
      cleanup , refl , refl
    recovery : R.Recoverable ⊤
    recovery = Proof.readOnly (λ _ → program)

  module PosteriorRecovery (writes : Posterior.State) (result : Inference.Result)
    (successful : Inference.Successful result) where
    intended : Store.World → Store.World
    intended before = Store.setNodes (Recompute.apply writes (Store.nodes before)) before

    Atomic : Store.World → ⊤ → Text ⊎ DB.Receipt → Store.World → Set
    Atomic before tt (inj₁ detail) after = after ≡ before
    Atomic before tt (inj₂ receipt) after = DB.Atomic before (intended before) receipt after

    answer : Text ⊎ DB.Receipt → Inference.Result
    answer (inj₁ detail) = Inference.failed detail
    answer (inj₂ DB.aborted) = Inference.publicationAborted
    answer (inj₂ DB.committed) = result

    module R = Recovery Store.World ⊤ Inference.Result (λ _ → ⊤) (λ _ → Text ⊎ DB.Receipt)
      Atomic (λ before after → after ≡ before) (λ _ _ → Store.World)
      (λ _ _ storeValue → storeValue) (λ _ storeValue → storeValue)
      Inference.Successful (λ _ → ⊤)

    success : (input : ⊤) → ∀ before reply after → Atomic before tt reply after →
      Inference.Successful (answer reply) → (index : ⊤) → after ≡ intended before
    success input before (inj₁ detail) after atomic () index
    success input before (inj₂ DB.aborted) after atomic () index
    success input before (inj₂ DB.committed) after DB.committedAll proof index = refl

    failedUnchanged : ∀ before reply after → Atomic before tt reply after →
      ¬ Inference.Successful (answer reply) → after ≡ before
    failedUnchanged before (inj₁ detail) after same notSuccessful = same
    failedUnchanged before (inj₂ DB.aborted) after DB.abortedNone notSuccessful = refl
    failedUnchanged before (inj₂ DB.committed) after atomic notSuccessful = ⊥-elim (notSuccessful successful)

    call : R.FinalCall ⊤
    call = record
      { effect = λ _ → tt
      ; answer = λ _ → answer
      ; expected = λ _ before _ → intended before
      ; success = success
      ; failureUnchanged = λ _ → failedUnchanged
      ; crashUnchanged = λ _ _ same → same
      }
    module Certified = R.FinalPublication call
    recovery : R.Recoverable ⊤
    recovery = Certified.finalPublication

  data EvidenceRequest : Set where
    oneEvidence : UUID → EvidenceRequest

  evidenceProgram : EvidenceRequest → Evidence.E.Script Result
  evidenceProgram (oneEvidence belief) = Evidence.E._>>=_ (Evidence.one belief nothing)
    (λ result → Evidence.E.done (evidenceResult result))

  evidenceSucceeded : Result → Set
  evidenceSucceeded (evidenceResult (inj₂ _)) = ⊤
  evidenceSucceeded _ = ⊥
  module EvidenceRecovery = Recovery Store.World Evidence.Effect Result (λ _ → ⊤) Evidence.Reply
    (λ before effect reply after → (after ≡ before) × Evidence.Observed before effect reply)
    (λ before after → after ≡ before)
    (λ _ _ → Store.World) (λ _ _ world → world)
    (λ _ world → world) evidenceSucceeded (λ _ → ⊤)
  module EvidenceProof = EvidenceRecovery.ReadOnly (λ _ _ _ _ observed → proj₁ observed)
    (λ _ _ same → same) (λ _ _ → refl)
  evidenceOperation : EvidenceRecovery.Recoverable EvidenceRequest
  evidenceOperation = EvidenceProof.readOnly evidenceProgram

  documentSearchSucceeded : DocumentQuery.Result → Set
  documentSearchSucceeded (DocumentQuery.found _) = ⊤
  documentSearchSucceeded _ = ⊥
  documentSearchReadOnly : Store.World → (effect : DocumentQuery.Effect) →
    DocumentQuery.Reply effect → Store.World → Set
  documentSearchReadOnly before effect reply after =
    (after ≡ before) × DocumentQuery.Observed documentDistance before effect reply
  module DocumentSearchRecovery = Recovery Store.World DocumentQuery.Effect DocumentQuery.Result
    (λ _ → ⊤) DocumentQuery.Reply
    documentSearchReadOnly
    (λ before after → after ≡ before)
    (λ _ _ → Store.World) (λ _ _ world → world)
    (λ _ world → world) documentSearchSucceeded (λ _ → ⊤)
  module DocumentSearchProof = DocumentSearchRecovery.ReadOnly (λ _ _ _ _ observed → proj₁ observed)
    (λ _ _ same → same) (λ _ _ → refl)
  DocumentSearch = Text × Maybe Text × Maybe ℕ
  documentSearchOperation : DocumentSearchRecovery.Recoverable DocumentSearch
  documentSearchOperation = DocumentSearchProof.readOnly
    (λ { (query , project , limit) → DocumentQuery.start embeddingsEnabled query limit project })

  PatternInput = Text × Text × Float × Maybe Text
  -- The second component is the returned value, not a database column. The
  -- observation follows its opaque UUID back to the actual stored pattern.
  PatternWorld = Store.World × Maybe Graph.PatternValues

  patternView : Maybe Graph.PatternValues → Maybe PatternInput
  patternView nothing = nothing
  patternView (just patternValue) = just
    (Graph.PatternValues.situation patternValue , Graph.PatternValues.approach patternValue ,
      Graph.PatternValues.successRate patternValue , Graph.PatternValues.project patternValue)

  patternObservation : PatternWorld → Maybe PatternInput
  patternObservation (store , nothing) = nothing
  patternObservation (store , just returned) = patternView
    (Records.getPattern (Graph.PatternValues.identity returned) (Store.patterns (Store.nodes store)))

  finishPattern : Mutation.Result → PatternWorld → PatternWorld
  finishPattern (Mutation.insertedPattern patternValue) (store , previous) = store , just patternValue
  finishPattern _ world = world

  patternSucceeded : Mutation.Result → Set
  patternSucceeded (Mutation.insertedPattern _) = ⊤
  patternSucceeded _ = ⊥

  PatternAtomic : PatternWorld → (effect : Mutation.Effect) → Mutation.Reply effect → PatternWorld → Set
  PatternAtomic (before , previous) (Mutation.createPattern situation approach success project) (inj₂ patternValue) (after , last) =
    (last ≡ previous) × PatternPublished situation approach success project patternValue before after
  PatternAtomic before _ _ after = after ≡ before

  module PatternRecovery = Recovery PatternWorld Mutation.Effect Mutation.Result (λ _ → ⊤)
    Mutation.Reply PatternAtomic (λ before after → after ≡ before)
    (λ _ _ → Maybe PatternInput) (λ _ _ → patternObservation) finishPattern patternSucceeded (λ _ → ⊤)

  patternProgram : PatternInput → Mutation.E.Script Mutation.Result
  patternProgram (situation , approach , success , project) = Mutation.makePattern situation approach success project

  patternInterrupted : ∀ input before after → PatternRecovery.Interrupted (patternProgram input) before after → after ≡ before
  patternInterrupted (situation , approach , success , project) before after attempt with GraphNumerics.probability success
  ... | false with attempt
  ...   | ()
  patternInterrupted (situation , approach , success , project) before after attempt | true with attempt
  ... | PatternRecovery.stopped same = same
  ... | PatternRecovery.replied {reply = inj₁ error} atomic ()
  ... | PatternRecovery.replied {reply = inj₂ value} atomic ()

  patternFailed : ∀ input before after → PatternRecovery.Failed (patternProgram input) before after → after ≡ before
  patternFailed (situation , approach , success , project) before after attempt with GraphNumerics.probability success
  ... | false with attempt
  ...   | PatternRecovery.failedReturn notSuccessful = refl
  patternFailed (situation , approach , success , project) before after attempt | true with attempt
  ... | PatternRecovery.failedReply {reply = inj₁ error} same (PatternRecovery.failedReturn notSuccessful) = same
  ... | PatternRecovery.failedReply {reply = inj₂ value} atomic (PatternRecovery.failedReturn notSuccessful) = ⊥-elim (notSuccessful tt)

  patternAchieves : ∀ input before after → PatternRecovery.Completed (patternProgram input) before after →
    patternObservation after ≡ just input
  patternAchieves (situation , approach , success , project) before after complete with GraphNumerics.probability success
  ... | false with complete
  ...   | PatternRecovery.returned ()
  patternAchieves (situation , approach , success , project) before after complete | true with complete
  ... | PatternRecovery.replied {reply = inj₁ error} atomic (PatternRecovery.returned ())
  ... | PatternRecovery.replied {reply = inj₂ value} {middle = (store , previous)}
    (unchanged , publication) (PatternRecovery.returned succeeded)
    rewrite PatternPublished.patternStored publication | PatternPublished.situationMatches publication |
      PatternPublished.approachMatches publication | PatternPublished.successMatches publication |
      PatternPublished.projectMatches publication = refl

  atomicPattern : PatternRecovery.AllOrNothing PatternInput
  atomicPattern = record
    { expected = λ input _ _ → just input
    ; script = patternProgram
    ; interruptedUnchanged = patternInterrupted
    ; failedUnchanged = patternFailed
    ; achieves = λ input before after complete _ → patternAchieves input before after complete
    }
  module PatternProof = PatternRecovery.Transactional atomicPattern
  patternOperation : PatternRecovery.Recoverable PatternInput
  patternOperation = PatternProof.transactional

  BeliefFields = Text × Float × Float × Maybe Text × Candidates.Memory
  BeliefWorld = Store.World × Maybe Graph.BeliefValues

  beliefFields : Graph.BeliefValues → BeliefFields
  beliefFields belief = Graph.BeliefValues.content belief , Graph.BeliefValues.probability belief ,
    Graph.BeliefValues.confidence belief , Graph.BeliefValues.project belief , Graph.BeliefValues.memory belief

  draftFields : BeliefEmbedding.Draft → BeliefFields
  draftFields proposal = BeliefEmbedding.Draft.content proposal , BeliefEmbedding.Draft.probability proposal ,
    BeliefEmbedding.Draft.confidence proposal , BeliefEmbedding.Draft.project proposal , BeliefEmbedding.Draft.memory proposal

  beliefView : Maybe Graph.BeliefValues → Maybe BeliefFields
  beliefView nothing = nothing
  beliefView (just belief) = just (beliefFields belief)

  beliefObservation : BeliefWorld → Maybe BeliefFields
  beliefObservation (store , nothing) = nothing
  beliefObservation (store , just returned) = beliefView
    (Ranking.lookup (Graph.BeliefValues.identity returned) (Store.beliefs store))

  finishBelief : BeliefEmbedding.Result → BeliefWorld → BeliefWorld
  finishBelief (inj₂ belief) (store , previous) = store , just belief
  finishBelief (inj₁ failure) world = world

  beliefSucceeded : BeliefEmbedding.Result → Set
  beliefSucceeded (inj₂ belief) = ⊤
  beliefSucceeded (inj₁ failure) = ⊥

  BeliefAtomic : BeliefWorld → (effect : BeliefEmbedding.Effect) → BeliefEmbedding.Reply effect → BeliefWorld → Set
  BeliefAtomic (before , previous) (BeliefEmbedding.publish proposal material) (inj₂ belief) (after , last) =
    (last ≡ previous) × BeliefPublished proposal material belief before after
  BeliefAtomic before _ _ after = after ≡ before

  module BeliefRecovery = Recovery BeliefWorld BeliefEmbedding.Effect BeliefEmbedding.Result (λ _ → ⊤)
    BeliefEmbedding.Reply BeliefAtomic (λ before after → after ≡ before)
    (λ _ _ → Maybe BeliefFields) (λ _ _ → beliefObservation) finishBelief beliefSucceeded (λ _ → ⊤)

  BeliefInput = BeliefEmbedding.Draft × BeliefEmbedding.Prepared

  publicationResult : Text ⊎ Graph.BeliefValues → BeliefEmbedding.Result
  publicationResult (inj₁ error) = inj₁ (BeliefEmbedding.publicationFailed error)
  publicationResult (inj₂ belief) = inj₂ belief

  beliefPublicationSuccess : ∀ proposal material before reply after →
    BeliefAtomic before (BeliefEmbedding.publish proposal material) reply after →
    beliefSucceeded (publicationResult reply) →
    beliefObservation (finishBelief (publicationResult reply) after) ≡ just (draftFields proposal)
  beliefPublicationSuccess proposal material before (inj₁ error) after atomic ()
  beliefPublicationSuccess proposal material before (inj₂ belief) (store , last) (unchanged , publication) succeeded
    rewrite BeliefPublished.beliefStored publication | BeliefPublished.contentMatches publication |
      BeliefPublished.probabilityMatches publication | BeliefPublished.confidenceMatches publication |
      BeliefPublished.projectMatches publication | BeliefPublished.memoryMatches publication = refl

  beliefCall : BeliefRecovery.FinalCall BeliefInput
  beliefCall = record
    { effect = λ { (proposal , material) → BeliefEmbedding.publish proposal material }
    ; answer = λ { (proposal , material) → publicationResult }
    ; expected = λ { (proposal , material) _ _ → just (draftFields proposal) }
    ; success = λ { (proposal , material) before reply after atomic succeeded _ →
        beliefPublicationSuccess proposal material before reply after atomic succeeded }
    ; failureUnchanged = λ { (proposal , material) before (inj₁ error) after same notSuccessful → same
                          ; (proposal , material) before (inj₂ belief) after atomic notSuccessful → ⊥-elim (notSuccessful tt) }
    ; crashUnchanged = λ _ _ same → same
    }
  module BeliefProof = BeliefRecovery.FinalPublication beliefCall
  beliefOperation : BeliefRecovery.Recoverable BeliefInput
  beliefOperation = BeliefProof.finalPublication

  record SearchRequest : Set where
    constructor searchRequest
    field
      query : Text
      limit : Maybe ℕ
      project : Maybe Text
      prefer : Maybe Candidates.Memory
      includeEvidence : Bool
      evidencePerBelief : Maybe ℕ

```

When a caller requests citations, retrieval determines which beliefs are worth
explaining. Looking up all passages before ranking would spend work on discarded
candidates. `SearchPhase` retains the retrieval state until there is a selection and
then carries the evidence script. `SearchReply` varies with the requested effect. A
reply to a citation lookup therefore cannot stand for a ranking result.

```agda
  data SearchPhase : Set where
    retrieving : Bool → Maybe ℕ → Retrieval.State → SearchPhase
    collectingEvidence : Text → Retrieval.SemanticStatus →
      Evidence.E.Script (Text ⊎ List Evidence.Grounded) → SearchPhase

  data SearchEffect : Set where
    retrieval : Retrieval.State → SearchEffect
    evidence : Evidence.Effect → SearchEffect

  SearchReply : SearchEffect → Set
  SearchReply (retrieval state) = Retrieval.Reply state
  SearchReply (evidence effect) = Evidence.Reply effect

  searchObserved : Store.World → (effect : SearchEffect) → SearchReply effect → Set
  searchObserved before (retrieval state) reply = retrievalObserved before state reply
  searchObserved before (evidence effect) reply = Evidence.Observed before effect reply

  searchSucceeded : Result → Set
  searchSucceeded (relevantResult _) = ⊤
  searchSucceeded (groundedResult (inj₂ _)) = ⊤
  searchSucceeded _ = ⊥

  module SearchRecovery = Recovery Store.World SearchEffect Result (λ _ → ⊤) SearchReply
    (λ before effect reply after → (after ≡ before) × searchObserved before effect reply)
    (λ before after → after ≡ before)
    (λ _ _ → Store.World) (λ _ _ world → world) (λ _ world → world) searchSucceeded (λ _ → ⊤)

  evidenceSearchNext : Text → Retrieval.SemanticStatus →
    Evidence.E.Script (Text ⊎ List Evidence.Grounded) → SearchRecovery.Next SearchPhase
  evidenceSearchNext context semantic (Evidence.E.done (inj₁ error)) =
    SearchRecovery.Next.returned (groundedResult (inj₁ error))
  evidenceSearchNext context semantic (Evidence.E.done (inj₂ beliefs)) =
    SearchRecovery.Next.returned (groundedResult (inj₂ (Retrieval.report context beliefs semantic)))
  evidenceSearchNext context semantic (Evidence.E.ask effect continuation) = SearchRecovery.Next.perform (evidence effect)
    (λ reply → collectingEvidence context semantic (continuation reply))

  searchNext : SearchPhase → SearchRecovery.Next SearchPhase
  searchNext (collectingEvidence context semantic program) = evidenceSearchNext context semantic program
  searchNext (retrieving false per (Retrieval.finished result)) = SearchRecovery.Next.returned (relevantResult result)
  searchNext (retrieving true per (Retrieval.finished result)) =
    evidenceSearchNext (Retrieval.Report.context result) (Retrieval.Report.semanticSearch result)
      (Evidence.many per (Retrieval.Report.beliefs result))
  searchNext (retrieving include per (Retrieval.failed error)) = SearchRecovery.Next.returned (failed error)
  searchNext (retrieving include per state@(Retrieval.overlay _)) = SearchRecovery.Next.perform (retrieval state)
    (λ reply → retrieving include per (Retrieve.advance state reply))
  searchNext (retrieving include per state@(Retrieval.beliefs _ _)) = SearchRecovery.Next.perform (retrieval state)
    (λ reply → retrieving include per (Retrieve.advance state reply))
  searchNext (retrieving include per state@(Retrieval.embedding _)) = SearchRecovery.Next.perform (retrieval state)
    (λ reply → retrieving include per (Retrieve.advance state reply))
  searchNext (retrieving include per state@(Retrieval.refreshOverlay _ _)) = SearchRecovery.Next.perform (retrieval state)
    (λ reply → retrieving include per (Retrieve.advance state reply))
  searchNext (retrieving include per state@(Retrieval.refreshRows _ _ _)) = SearchRecovery.Next.perform (retrieval state)
    (λ reply → retrieving include per (Retrieve.advance state reply))
  searchNext (retrieving include per state@(Retrieval.vectorQuery _ _ _ _ _)) = SearchRecovery.Next.perform (retrieval state)
    (λ reply → retrieving include per (Retrieve.advance state reply))
  searchNext (retrieving include per state@(Retrieval.closure _ _ _)) = SearchRecovery.Next.perform (retrieval state)
    (λ reply → retrieving include per (Retrieve.advance state reply))
  searchNext (retrieving include per state@(Retrieval.neighbors _ _ _ _ _ _)) = SearchRecovery.Next.perform (retrieval state)
    (λ reply → retrieving include per (Retrieve.advance state reply))

  searchMachine : SearchRecovery.Machine SearchPhase
  searchMachine = record { next = searchNext }
  module SearchProof = SearchRecovery.ReadOnlyMachine searchMachine (λ _ _ _ _ observed → proj₁ observed)
    (λ _ _ same → same) (λ _ _ → refl)

  searchOperation : SearchProof.RecoverableFor SearchRequest
  searchOperation = SearchProof.readOnly (λ request → retrieving
    (SearchRequest.includeEvidence request) (SearchRequest.evidencePerBelief request)
    (Retrieval.overlay (Retrieval.request (SearchRequest.query request) (SearchRequest.limit request)
      (SearchRequest.project request) (SearchRequest.prefer request) embeddingsEnabled)))

  contextSucceeded : Result → Set
  contextSucceeded (contextResult _) = ⊤
  contextSucceeded _ = ⊥
  module ContextRecovery = Recovery Store.World Context.State Result (λ _ → ⊤) Context.Reply
    (λ before effect reply after → (after ≡ before) × contextObserved before effect reply) (λ before after → after ≡ before)
    (λ _ _ → Store.World) (λ _ _ world → world) (λ _ world → world) contextSucceeded (λ _ → ⊤)

  contextNext : Context.State → ContextRecovery.Next Context.State
  contextNext (Context.finished result) = ContextRecovery.Next.returned (contextResult result)
  contextNext (Context.failed error) = ContextRecovery.Next.returned (failed error)
  contextNext Context.invalidInput = ContextRecovery.Next.returned invalidContext
  contextNext Context.invalidAssessment = ContextRecovery.Next.returned invalidAssessment
  contextNext state@(Context.retrieving _ _) = ContextRecovery.Next.perform state (LearningContext.advance state)
  contextNext state@(Context.patternResults _ _) = ContextRecovery.Next.perform state (LearningContext.advance state)
  contextNext state@(Context.assessmentGroups _ _ _) = ContextRecovery.Next.perform state (LearningContext.advance state)

  contextMachine : ContextRecovery.Machine Context.State
  contextMachine = record { next = contextNext }
  module ContextProof = ContextRecovery.ReadOnlyMachine contextMachine (λ _ _ _ _ same → proj₁ same)
    (λ _ _ same → same) (λ _ _ → refl)
  ContextInput = Text × Text × Maybe ℕ
  contextOperation : ContextProof.RecoverableFor ContextInput
  contextOperation = ContextProof.readOnly (λ { (query , project , limit) →
    LearningContext.begin (Context.contextRequest query project limit embeddingsEnabled) })

  OrdinaryRelation : Mutation.Statement → Set
  OrdinaryRelation (Mutation.insertEdge from to Relations.defeats weight) = ⊥
  OrdinaryRelation _ = ⊤

  data AdmissionFault : Set where
    groundingInput relationWeight requestIdentity invalidBeliefOrigin retirementPolicy : AdmissionFault
    beliefDecision : BeliefEmbedding.Failure → AdmissionFault
    documentProblem : Text → AdmissionFault
    documentShape documentBackend : AdmissionFault

  admissionResult : AdmissionFault → Result
  admissionResult groundingInput = invalidGrounding
  admissionResult relationWeight = mutated Mutation.invalidEdgeWeight
  admissionResult invalidBeliefOrigin = mutated Mutation.invalidOrigin
  admissionResult (beliefDecision failure) = mutated (Mutation.embeddingFailed failure)
  admissionResult requestIdentity = invalidRequestIdentity
  admissionResult retirementPolicy = needsDecision
    (Envelope.literal "Sweeping is paused: [retirement].grace_hours is unset. No deletion was attempted.")
    (Envelope.literal "Ask the user to choose a retention period in configuration, then retry. Do not choose it for the user or pass a per-call override.")
  admissionResult (documentProblem detail) = documentResult (Document.failed detail)
  admissionResult documentShape = documentResult Document.invalidEmbeddingShape
  admissionResult documentBackend = documentResult Document.embeddingsDisabled

  data PreparationRequest : Set where
    prepareReembedInput : PreparationRequest
    stopBeliefWorkInput : UUID → PreparationRequest
    stopProjectWorkInput stopDocumentWorkInput : Text → PreparationRequest
    stopSweepWorkInput : List UUID → PreparationRequest
    prepareBeliefInput : (proposal : BeliefEmbedding.Draft) →
      BeliefEmbedding.admit embeddingsEnabled proposal ≡ nothing → PreparationRequest
    canonicalLoadInput readDocumentInput : Text → Maybe Text → PreparationRequest
    embedDocumentInput : Text → List DocumentStore.Chunk → PreparationRequest
    canonicalClearInput : Text → PreparationRequest
    prepareReviewInput : (q : Learning.Request) → Learn.T.Transaction q →
      LearningStore.World → Observation.Snapshot → PreparationRequest

  PreparationReply : PreparationRequest → Set
  PreparationReply prepareReembedInput = Reembedding.Preparation
  PreparationReply (stopBeliefWorkInput _) = ⊤
  PreparationReply (stopProjectWorkInput _) = ⊤
  PreparationReply (stopDocumentWorkInput _) = ⊤
  PreparationReply (stopSweepWorkInput _) = ⊤
  PreparationReply (prepareBeliefInput proposal admitted) = BeliefEmbedding.Preparation
  PreparationReply (canonicalLoadInput path project) = Text ⊎ Text
  PreparationReply (readDocumentInput path project) = Text ⊎ Text
  PreparationReply (embedDocumentInput path chunks) = Text ⊎ List Store.Vector
  PreparationReply (canonicalClearInput path) = Text ⊎ Text
  PreparationReply (prepareReviewInput q tx proposed value) = ReviewMaterialReply

  PreparationResult = Σ PreparationRequest PreparationReply

  module PreparationRecovery = Recovery Store.World PreparationRequest PreparationResult
    (λ _ → ⊤) PreparationReply (λ before _ _ after → after ≡ before)
    (λ before after → after ≡ before) (λ _ _ → Store.World)
    (λ _ _ world → world) (λ _ world → world) (λ _ → ⊤) (λ _ → ⊤)
  module PreparationProof = PreparationRecovery.ReadOnly
    (λ _ _ _ _ same → same) (λ _ _ same → same) (λ _ _ → refl)

  preparationProgram : PreparationRequest → PreparationRecovery.E.Script PreparationResult
  preparationProgram request = PreparationRecovery.E.ask request
    (λ reply → PreparationRecovery.E.done (request , reply))

  preparationOperation : PreparationRecovery.Recoverable PreparationRequest
  preparationOperation = PreparationProof.readOnly preparationProgram

  -- Every executable phase is registered here with its concrete recovery
  -- instance. The public state constructor accepts only its certified run
  -- state; adding a phase requires completing all three exhaustive mappings.
```

This is the inventory of business operations available to the dispatcher. Adding an
untyped escape for arbitrary scripts would let new work run without recovery
evidence. Instead follow any constructor through `Certificate`, `operation` and
`RunState`. The constructor determines which proof is required, which computation is
run and what progress can be represented.

```agda
  data OperationRequest : Set where
    reembeddingPhase : (ids : List UUID) → Reembedding.PreparedVectors ids → OperationRequest
    learningDiscardPhase : (q : Learning.Request) → (tx : Learn.T.Transaction q) →
      (reason guidance : Text) → OperationRequest
    capabilityPhase : OperationRequest
    defeatPhase : (from to : UUID) → (weight : Number) → OperationRequest
    patternPhase : (input : PatternInput) → OperationRequest
    preparationPhase : (request : PreparationRequest) → OperationRequest
    beliefPhase : (input : BeliefInput) → OperationRequest
    relationPhase : (command : Mutation.Statement) → OrdinaryRelation command → OperationRequest
    readPhase : (request : Read.Request) → OperationRequest
    deletePhase : (kind : Deletion.Kind) → (id : UUID) → OperationRequest
    forgetPhase : (project : Text) → OperationRequest
    inferencePreparationPhase : (request : Inference.Request) → OperationRequest
    posteriorPhase : (writes : Posterior.State) → (result : Inference.Result) → (successful : Inference.Successful result) → OperationRequest
    sweepPhase : (ids : List UUID) → OperationRequest
    inferenceQueryPhase : (request : Inference.ReadRequest) → OperationRequest
    groundPhase : (request : Ground.Request) → OperationRequest
    evidencePhase : (request : EvidenceRequest) → OperationRequest
    documentPublicationPhase : (path : Text) → (chunks : List DocumentStore.Chunk) → (vectors : List Store.Vector) → OperationRequest
    documentClearPhase : (path : Text) → OperationRequest
    documentQueryPhase : (request : DocumentSearch) → OperationRequest
    learningPreparationPhase : (q : Learning.Request) → OperationRequest
    learningPublicationPhase : (q : Learning.Request) → (tx : Learn.T.Transaction q) → (proposed : LearningStore.World) → (value : Observation.Snapshot) → (materials : List ReviewMaterial.Material) → OperationRequest
    queryPhase : (request : Query.Request) → OperationRequest
    searchPhase : (request : SearchRequest) → OperationRequest
    contextPhase : (input : ContextInput) → OperationRequest

  Certificate : OperationRequest → Set
  Certificate (reembeddingPhase ids material) = Reembed.R.Recoverable ids material ⊤
  Certificate (learningDiscardPhase q tx reason guidance) = LearningDiscard.R.Recoverable q tx reason guidance ⊤
  Certificate capabilityPhase = Capability.Recoverable ⊤
  Certificate (defeatPhase from to weight) = DefeatRecovery.Proof.Recoverable from to weight ⊤
  Certificate (patternPhase input) = PatternRecovery.Recoverable PatternInput
  Certificate (preparationPhase request) = PreparationRecovery.Recoverable PreparationRequest
  Certificate (beliefPhase input) = BeliefRecovery.Recoverable BeliefInput
  Certificate (relationPhase command admitted) = RelationRecovery.Proof.Recoverable command ⊤
  Certificate (readPhase request) = ReadRecovery.Recoverable Read.Request
  Certificate (deletePhase kind id) = DeleteRecovery.R.Recoverable kind id ⊤
  Certificate (forgetPhase project) = Standalone.R.Recoverable project ⊤
  Certificate (inferencePreparationPhase request) = InferencePreparationRecovery.Recoverable Inference.Request
  Certificate (posteriorPhase writes result successful) = PosteriorRecovery.R.Recoverable writes result successful ⊤
  Certificate (sweepPhase ids) = Sweep.Certified.R.Recoverable ids ⊤
  Certificate (inferenceQueryPhase request) = InferenceQueryRecovery.Recoverable Inference.ReadRequest
  Certificate (groundPhase request) = GroundRecovery.R.Recoverable request ⊤
  Certificate (evidencePhase request) = EvidenceRecovery.Recoverable EvidenceRequest
  Certificate (documentPublicationPhase path chunks vectors) = DocumentReplaceRecovery.R.Recoverable path chunks vectors ⊤
  Certificate (documentClearPhase path) = DocumentClearRecovery.R.Recoverable path ⊤
  Certificate (documentQueryPhase request) = DocumentSearchRecovery.Recoverable DocumentSearch
  Certificate (learningPreparationPhase q) = LearningRecovery.P.Recoverable q ⊤
  Certificate (learningPublicationPhase q tx proposed value materials) = LearningRecovery.Commit.R.Recoverable q tx proposed value materials ⊤
  Certificate (queryPhase request) = QueryRecovery.Recoverable Query.Request
  Certificate (searchPhase request) = SearchProof.RecoverableFor SearchRequest
  Certificate (contextPhase input) = ContextProof.RecoverableFor ContextInput

  operation : (request : OperationRequest) → Certificate request
  operation (reembeddingPhase ids material) = Reembed.recovery ids material
  operation (learningDiscardPhase q tx reason guidance) = LearningDiscard.recovery q tx reason guidance
  operation capabilityPhase = capabilityOperation
  operation (defeatPhase from to weight) = DefeatRecovery.recovery from to weight
  operation (patternPhase input) = patternOperation
  operation (preparationPhase request) = preparationOperation
  operation (beliefPhase input) = beliefOperation
  operation (relationPhase command admitted) = RelationRecovery.recovery command
  operation (readPhase request) = readOperation
  operation (deletePhase kind id) = DeleteRecovery.recovery kind id
  operation (forgetPhase project) = Standalone.recovery project
  operation (inferencePreparationPhase request) = inferencePreparationOperation
  operation (posteriorPhase writes result successful) = PosteriorRecovery.recovery writes result successful
  operation (sweepPhase ids) = Sweep.Certified.recovery ids
  operation (inferenceQueryPhase request) = inferenceQueryOperation
  operation (groundPhase request) = GroundRecovery.recovery request
  operation (evidencePhase request) = evidenceOperation
  operation (documentPublicationPhase path chunks vectors) = DocumentReplaceRecovery.recovery path chunks vectors
  operation (documentClearPhase path) = DocumentClearRecovery.recovery path
  operation (documentQueryPhase request) = documentSearchOperation
  operation (learningPreparationPhase q) = LearningRecovery.preparation q
  operation (learningPublicationPhase q tx proposed value materials) = LearningRecovery.Commit.recovery q tx proposed value materials
  operation (queryPhase request) = queryOperation
  operation (searchPhase request) = searchOperation
  operation (contextPhase input) = contextOperation

  RunState : OperationRequest → Set
  RunState (reembeddingPhase ids material) = Reembed.R.RunState ids material (operation (reembeddingPhase ids material)) tt
  RunState (learningDiscardPhase q tx reason guidance) =
    LearningDiscard.R.RunState q tx reason guidance (operation (learningDiscardPhase q tx reason guidance)) tt
  RunState capabilityPhase = Capability.RunState (operation capabilityPhase) tt
  RunState (defeatPhase from to weight) = DefeatRecovery.Proof.RunState from to weight (operation (defeatPhase from to weight)) tt
  RunState (patternPhase input) = PatternRecovery.RunState (operation (patternPhase input)) input
  RunState (preparationPhase request) = PreparationRecovery.RunState (operation (preparationPhase request)) request
  RunState (beliefPhase input) = BeliefRecovery.RunState (operation (beliefPhase input)) input
  RunState (relationPhase command admitted) = RelationRecovery.Proof.RunState command (operation (relationPhase command admitted)) tt
  RunState (readPhase request) = ReadRecovery.RunState (operation (readPhase request)) request
  RunState (deletePhase kind id) = DeleteRecovery.R.RunState kind id (operation (deletePhase kind id)) tt
  RunState (forgetPhase project) = Standalone.R.RunState project (operation (forgetPhase project)) tt
  RunState (inferencePreparationPhase request) = InferencePreparationRecovery.RunState (operation (inferencePreparationPhase request)) request
  RunState (posteriorPhase writes result successful) = PosteriorRecovery.R.RunState writes result successful (operation (posteriorPhase writes result successful)) tt
  RunState (sweepPhase ids) = Sweep.Certified.R.RunState ids (operation (sweepPhase ids)) tt
  RunState (inferenceQueryPhase request) = InferenceQueryRecovery.RunState (operation (inferenceQueryPhase request)) request
  RunState (groundPhase request) = GroundRecovery.R.RunState request (operation (groundPhase request)) tt
  RunState (evidencePhase request) = EvidenceRecovery.RunState (operation (evidencePhase request)) request
  RunState (documentPublicationPhase path chunks vectors) = DocumentReplaceRecovery.R.RunState path chunks vectors (operation (documentPublicationPhase path chunks vectors)) tt
  RunState (documentClearPhase path) = DocumentClearRecovery.R.RunState path (operation (documentClearPhase path)) tt
  RunState (documentQueryPhase request) = DocumentSearchRecovery.RunState (operation (documentQueryPhase request)) request
  RunState (learningPreparationPhase q) = LearningRecovery.P.RunState q (operation (learningPreparationPhase q)) tt
  RunState (learningPublicationPhase q tx proposed value materials) = LearningRecovery.Commit.R.RunState q tx proposed value materials (operation (learningPublicationPhase q tx proposed value materials)) tt
  RunState (queryPhase request) = QueryRecovery.RunState (operation (queryPhase request)) request
  RunState (searchPhase request) = SearchRecovery.RunState (operation (searchPhase request)) request
  RunState (contextPhase input) = ContextRecovery.RunState (operation (contextPhase input)) input

```

A request can still need interpretation. A correctable input has already failed
admission. A running operation has a selected recovery contract. Merging those
states would force every later operation to recheck whether its inputs had been
accepted.

| Case | What the caller can infer |
| --- | --- |
| requestState | Interpretation is outstanding |
| correcting | The request needs correction before any effect |
| running | The operation and its progress evidence belong together |

```agda
  data State : Set where
    running : (request : OperationRequest) → RunState request → State
    correcting : AdmissionFault → State
    requestState : Envelope.Identity → State → State

  pattern discardingLearning q tx reason guidance state = running (learningDiscardPhase q tx reason guidance) state
  pattern publishingReembed ids material state = running (reembeddingPhase ids material) state

  pattern capabilityState state = running capabilityPhase state
  pattern defeatState from to weight state = running (defeatPhase from to weight) state
  pattern patternState input state = running (patternPhase input) state
  pattern preparationState request state = running (preparationPhase request) state
  pattern publishingBelief input state = running (beliefPhase input) state
  pattern relationState command admitted state = running (relationPhase command admitted) state
  pattern readState request state = running (readPhase request) state
  pattern deleteState kind id state = running (deletePhase kind id) state
  pattern standaloneForgetState project state = running (forgetPhase project) state
  pattern preparingInference request state = running (inferencePreparationPhase request) state
  pattern publishingPosteriors writes result successful state = running (posteriorPhase writes result successful) state
  pattern sweeping ids state = running (sweepPhase ids) state
  pattern inferenceQueryState request state = running (inferenceQueryPhase request) state
  pattern groundState request state = running (groundPhase request) state
  pattern evidenceState request state = running (evidencePhase request) state
  pattern publishingDocument path chunks vectors state = running (documentPublicationPhase path chunks vectors) state
  pattern clearingDocument path state = running (documentClearPhase path) state
  pattern documentQueryState request state = running (documentQueryPhase request) state
  pattern preparingLearning q state = running (learningPreparationPhase q) state
  pattern publishingLearning q tx proposed value materials state = running (learningPublicationPhase q tx proposed value materials) state
  pattern queryState request state = running (queryPhase request) state
  pattern searchState request state = running (searchPhase request) state
  pattern contextState input state = running (contextPhase input) state

  beginPreparation : PreparationRequest → State
  beginPreparation request = preparationState request (PreparationRecovery.start preparationOperation request)

  preparingBelief : (proposal : BeliefEmbedding.Draft) →
    BeliefEmbedding.admit embeddingsEnabled proposal ≡ nothing → State
  preparingBelief proposal admitted = beginPreparation (prepareBeliefInput proposal admitted)

  canonicalizingDocumentLoad : Text → Maybe Text → State
  canonicalizingDocumentLoad path project = beginPreparation (canonicalLoadInput path project)

  canonicalizingDocumentClear : Text → State
  canonicalizingDocumentClear path = beginPreparation (canonicalClearInput path)

  data Effect : Set where
    reembedPreparationEffect : Effect
    reembedCommitEffect : (ids : List UUID) → Reembedding.PreparedVectors ids → Effect
    -- These effects complete only after ownership is revoked and all matching
    -- active work, including native embedding in other copies, has stopped.
    revokeBeliefWork : UUID → Effect
    revokeProjectWork revokeDocumentWork : Text → Effect
    revokeSelectionWork : List UUID → Effect
    learningMaterialEffect : (q : Learning.Request) → Learn.T.Transaction q →
      LearningStore.World → Observation.Snapshot → Effect
    learningDiscardEffect : (q : Learning.Request) → Learn.T.Transaction q → Effect
    mutationEffect : Mutation.Effect → Effect
    readEffect : Read.Effect → Effect
    deleteEffect : Delete.T.Effect → Effect
    forgetEffect : Forget.Effect → Effect
    inferenceEffect : Inference.Effect → Effect
    inferenceQueryEffect : Inference.ReadEffect → Effect
    inferencePreparationEffect : Inference.ReadEffect → Effect
    sweepEffect : Sweep.S.Effect → Effect
    groundEffect : Grounding.T.Effect → Effect
    evidenceEffect : Evidence.Effect → Effect
    documentEffect : Document.Effect → Effect
    documentClearEffect : Document.T.Effect → Effect
    documentPublicationEffect : Document.T.Effect → Effect
    documentQueryEffect : DocumentQuery.Effect → Effect
    learningPreparationEffect : (q : Learning.Request) → Learn.PreparationEffect q → Effect
    learningCommitEffect : (q : Learning.Request) → Learn.T.Transaction q →
      LearningStore.World → Observation.Snapshot → List ReviewMaterial.Material → Effect
    queryEffect : Query.Effect → Effect
    searchEffect : SearchEffect → Effect
    contextEffect : Context.State → Effect

  Reply : Effect → Set
  Reply reembedPreparationEffect = Reembedding.Preparation
  Reply (reembedCommitEffect ids material) = Reembed.Reply ids material
  Reply (revokeBeliefWork _) = ⊤
  Reply (revokeProjectWork _) = ⊤
  Reply (revokeDocumentWork _) = ⊤
  Reply (revokeSelectionWork _) = ⊤
  Reply (learningMaterialEffect q tx proposed value) = ReviewMaterialReply
  Reply (learningDiscardEffect q tx) = Learn.T.Cleanup q
  Reply (mutationEffect e) = Mutation.Reply e
  Reply (readEffect e) = Read.Reply e
  Reply (deleteEffect e) = Delete.T.Reply e
  Reply (forgetEffect e) = Forget.Reply e
  Reply (inferenceEffect e) = Inference.Reply e
  Reply (inferenceQueryEffect e) = Inference.ReadReply e
  Reply (inferencePreparationEffect e) = Inference.ReadReply e
  Reply (sweepEffect e) = Sweep.S.Reply e
  Reply (groundEffect e) = Grounding.T.Reply e
  Reply (evidenceEffect e) = Evidence.Reply e
  Reply (documentEffect e) = Document.Reply e
  Reply (documentClearEffect e) = Document.T.Reply e
  Reply (documentPublicationEffect e) = Document.T.Reply e
  Reply (documentQueryEffect e) = DocumentQuery.Reply e
  Reply (learningPreparationEffect q e) = Learn.PreparationReply q e
  Reply (learningCommitEffect q tx proposed value materials) = Learn.T.CommitReply q
  Reply (queryEffect e) = Query.Reply e
  Reply (searchEffect effect) = SearchReply effect
  Reply (contextEffect s) = Context.Reply s

  data Next : Set where
    complete : Result → Next
    perform : (effect : Effect) → (Reply effect → State) → Next

  deletionNext : ∀ kind id → DeleteRecovery.R.RunState kind id (DeleteRecovery.recovery kind id) tt → Next
  deletionNext kind id (DeleteRecovery.R.running events (DeleteRecovery.R.E.done result) prefix) = complete (deleted result)
  deletionNext kind id (DeleteRecovery.R.running events (DeleteRecovery.R.E.ask effect continuation) prefix) =
    perform (deleteEffect effect) (λ reply → deleteState kind id
      (DeleteRecovery.R.advance kind id (DeleteRecovery.recovery kind id) tt events effect continuation prefix refl reply))

  projectDeletionNext : ∀ project → Standalone.R.RunState project (Standalone.recovery project) tt → Next
  projectDeletionNext project (Standalone.R.running events (Standalone.R.E.done result) prefix) = complete (forgotten result)
  projectDeletionNext project (Standalone.R.running events (Standalone.R.E.ask effect continuation) prefix) =
    perform (forgetEffect effect) (λ reply → standaloneForgetState project
      (Standalone.R.advance project (Standalone.recovery project) tt events effect continuation prefix refl reply))

  reembedNext : ∀ ids material →
    Reembed.R.RunState ids material (Reembed.recovery ids material) tt → Next
  reembedNext ids material (Reembed.R.running events (Reembed.R.E.done result) prefix) =
    complete (reembeddingResult result)
  reembedNext ids material (Reembed.R.running events (Reembed.R.E.ask tt continuation) prefix) =
    perform (reembedCommitEffect ids material) (λ reply → publishingReembed ids material
      (Reembed.R.advance ids material (Reembed.recovery ids material) tt events tt continuation prefix refl reply))

  learningCommitNext : ∀ q tx proposed value materials →
    LearningRecovery.Commit.R.RunState q tx proposed value materials
      (LearningRecovery.Commit.recovery q tx proposed value materials) tt → Next
  learningCommitNext q tx proposed value materials (LearningRecovery.Commit.R.running events
    (LearningRecovery.Commit.R.E.done answer) prefix) = complete (learned q answer)
  learningCommitNext q tx proposed value materials (LearningRecovery.Commit.R.running events
    (LearningRecovery.Commit.R.E.ask tt continuation) prefix) =
    perform (learningCommitEffect q tx proposed value materials) (λ reply → publishingLearning q tx proposed value materials
      (LearningRecovery.Commit.R.advance q tx proposed value materials
        (LearningRecovery.Commit.recovery q tx proposed value materials) tt events tt continuation prefix refl reply))

  discardLearningNext : ∀ q tx reason guidance →
    LearningDiscard.R.RunState q tx reason guidance (LearningDiscard.recovery q tx reason guidance) tt → Next
  discardLearningNext q tx reason guidance (LearningDiscard.R.running events
    (LearningDiscard.R.E.done result) prefix) = complete result
  discardLearningNext q tx reason guidance (LearningDiscard.R.running events
    (LearningDiscard.R.E.ask tt continuation) prefix) =
    perform (learningDiscardEffect q tx) (λ cleanup → discardingLearning q tx reason guidance
      (LearningDiscard.R.advance q tx reason guidance (LearningDiscard.recovery q tx reason guidance) tt
        events tt continuation prefix refl cleanup))

  posteriorNext : ∀ writes result successful →
    PosteriorRecovery.R.RunState writes result successful (PosteriorRecovery.recovery writes result successful) tt → Next
  posteriorNext writes result successful (PosteriorRecovery.R.running events
    (PosteriorRecovery.R.E.done answer) prefix) = complete (inferred answer)
  posteriorNext writes result successful (PosteriorRecovery.R.running events
    (PosteriorRecovery.R.E.ask tt continuation) prefix) =
    perform (inferenceEffect (Inference.persistBeta writes)) (λ reply → publishingPosteriors writes result successful
      (PosteriorRecovery.R.advance writes result successful (PosteriorRecovery.recovery writes result successful) tt
        events tt continuation prefix refl reply))

  sweepNext : ∀ ids → Sweep.Certified.R.RunState ids (Sweep.Certified.recovery ids) tt → Next
  sweepNext ids (Sweep.Certified.R.running events (Sweep.S.E.done result) prefix) = complete (swept result)
  sweepNext ids (Sweep.Certified.R.running events (Sweep.S.E.ask effect continuation) prefix) =
    perform (sweepEffect effect) (λ reply → sweeping ids
      (Sweep.Certified.R.advance ids (Sweep.Certified.recovery ids) tt events effect continuation prefix refl reply))

  evidenceNext : (request : EvidenceRequest) → EvidenceRecovery.RunState evidenceOperation request → Next
  evidenceNext request (EvidenceRecovery.running events (EvidenceRecovery.E.done result) prefix) = complete result
  evidenceNext request (EvidenceRecovery.running events (EvidenceRecovery.E.ask effect continuation) prefix) =
    perform (evidenceEffect effect) (λ reply → evidenceState request
      (EvidenceRecovery.advance evidenceOperation request events effect continuation prefix refl reply))

  beliefPublicationNext : (input : BeliefInput) → BeliefRecovery.RunState beliefOperation input → Next
  beliefPublicationNext input (BeliefRecovery.running events (BeliefRecovery.E.done (inj₁ failure)) prefix) =
    complete (mutated (Mutation.embeddingFailed failure))
  beliefPublicationNext input (BeliefRecovery.running events (BeliefRecovery.E.done (inj₂ belief)) prefix) =
    complete (mutated (Mutation.insertedBelief belief))
  beliefPublicationNext input (BeliefRecovery.running events (BeliefRecovery.E.ask effect continuation) prefix) =
    perform (mutationEffect (Mutation.embedding effect)) (λ reply → publishingBelief input
      (BeliefRecovery.advance beliefOperation input events effect continuation prefix refl reply))

  documentPublicationNext : ∀ path chunks vectors →
    DocumentReplaceRecovery.R.RunState path chunks vectors
      (DocumentReplaceRecovery.recovery path chunks vectors) tt → Next
  documentPublicationNext path chunks vectors (DocumentReplaceRecovery.R.running events
    (Document.T.E.done result) prefix) = complete (documentResult (Document.replaceOutcome result))
  documentPublicationNext path chunks vectors (DocumentReplaceRecovery.R.running events
    (Document.T.E.ask effect continuation) prefix) =
    perform (documentPublicationEffect effect) (λ reply → publishingDocument path chunks vectors
      (DocumentReplaceRecovery.R.advance path chunks vectors (DocumentReplaceRecovery.recovery path chunks vectors) tt
        events effect continuation prefix refl reply))

  documentClearNext : ∀ path →
    DocumentClearRecovery.R.RunState path (DocumentClearRecovery.recovery path) tt → Next
  documentClearNext path (DocumentClearRecovery.R.running events (Document.T.E.done result) prefix) =
    complete (documentResult (Document.clearOutcome result))
  documentClearNext path (DocumentClearRecovery.R.running events (Document.T.E.ask effect continuation) prefix) =
    perform (documentClearEffect effect) (λ reply → clearingDocument path
      (DocumentClearRecovery.R.advance path (DocumentClearRecovery.recovery path) tt
        events effect continuation prefix refl reply))

  preparationExternal : (request : PreparationRequest) → (PreparationReply request → State) → Next
  preparationExternal prepareReembedInput continuation = perform reembedPreparationEffect continuation
  preparationExternal (stopBeliefWorkInput id) continuation = perform (revokeBeliefWork id) continuation
  preparationExternal (stopProjectWorkInput project) continuation = perform (revokeProjectWork project) continuation
  preparationExternal (stopDocumentWorkInput path) continuation = perform (revokeDocumentWork path) continuation
  preparationExternal (stopSweepWorkInput ids) continuation = perform (revokeSelectionWork ids) continuation
  preparationExternal (prepareBeliefInput proposal admitted) continuation =
    perform (mutationEffect (Mutation.embedding (BeliefEmbedding.prepare proposal))) continuation
  preparationExternal (canonicalLoadInput path project) continuation =
    perform (documentEffect (Document.canonicalize path)) continuation
  preparationExternal (readDocumentInput path project) continuation =
    perform (documentEffect (Document.readUTF8 path)) continuation
  preparationExternal (embedDocumentInput path chunks) continuation =
    perform (documentEffect (Document.embed (map DocumentStore.Chunk.content chunks))) continuation
  preparationExternal (canonicalClearInput path) continuation =
    perform (documentEffect (Document.canonicalize path)) continuation
  preparationExternal (prepareReviewInput q tx proposed value) continuation =
    perform (learningMaterialEffect q tx proposed value) continuation

  preparationFirst : PreparationRequest → Next
  preparationFirst request = preparationExternal request (λ reply → preparationState request
    (PreparationRecovery.advance preparationOperation request [] request
      (λ received → PreparationRecovery.E.done (request , received))
      (PreparationRecovery.MachineRuns.stopped _) refl reply))

  clearDocumentPath : Text → Text ⊎ Text → Text
  clearDocumentPath supplied (inj₁ detail) = supplied
  clearDocumentPath supplied (inj₂ canonical) = canonical

  preparationComplete : PreparationResult → Next
  preparationComplete (prepareReembedInput , Reembedding.needsInput reason guidance) = complete (needsDecision reason guidance)
  preparationComplete (prepareReembedInput , Reembedding.ready ids material) =
    reembedNext ids material (Reembed.R.start ids material (Reembed.recovery ids material) tt)
  preparationComplete (stopBeliefWorkInput id , tt) = deletionNext Deletion.belief id
    (DeleteRecovery.R.start Deletion.belief id (DeleteRecovery.recovery Deletion.belief id) tt)
  preparationComplete (stopProjectWorkInput project , tt) = projectDeletionNext project
    (Standalone.R.start project (Standalone.recovery project) tt)
  preparationComplete (stopDocumentWorkInput path , tt) = documentClearNext path
    (DocumentClearRecovery.R.start path (DocumentClearRecovery.recovery path) tt)
  preparationComplete (stopSweepWorkInput ids , tt) = sweepNext ids
    (Sweep.Certified.R.start ids (Sweep.Certified.recovery ids) tt)
  preparationComplete (prepareBeliefInput proposal admitted , BeliefEmbedding.askUser reason guidance) =
    complete (admissionResult (beliefDecision (BeliefEmbedding.needsInput reason guidance)))
  preparationComplete (prepareBeliefInput proposal admitted , BeliefEmbedding.ready material) =
    beliefPublicationNext (proposal , material) (BeliefRecovery.start beliefOperation (proposal , material))
  preparationComplete (canonicalLoadInput path project , inj₁ detail) = complete (admissionResult (documentProblem detail))
  preparationComplete (canonicalLoadInput path project , inj₂ canonical) = preparationFirst (readDocumentInput canonical project)
  preparationComplete (readDocumentInput path project , inj₁ detail) = complete (admissionResult (documentProblem detail))
  preparationComplete (readDocumentInput path project , inj₂ text) =
    preparationFirst (embedDocumentInput path (Document.chunksFrom chunkIdentity path project text))
  preparationComplete (embedDocumentInput path chunks , inj₁ detail) = complete (admissionResult (documentProblem detail))
  preparationComplete (embedDocumentInput path chunks , inj₂ vectors) with Document.P.align chunks vectors
  ... | nothing = complete (admissionResult documentShape)
  ... | just aligned = documentPublicationNext path chunks vectors
    (DocumentReplaceRecovery.R.start path chunks vectors (DocumentReplaceRecovery.recovery path chunks vectors) tt)
  preparationComplete (canonicalClearInput path , resolution) = preparationFirst (stopDocumentWorkInput selected)
    where selected = clearDocumentPath path resolution
  preparationComplete (prepareReviewInput q tx proposed value , materialNeedsInput reason guidance) =
    discardLearningNext q tx reason guidance
      (LearningDiscard.R.start q tx reason guidance (LearningDiscard.recovery q tx reason guidance) tt)
  preparationComplete (prepareReviewInput q tx proposed value , materialReady materials) =
    learningCommitNext q tx proposed value materials
      (LearningRecovery.Commit.R.start q tx proposed value materials
        (LearningRecovery.Commit.recovery q tx proposed value materials) tt)

  learningPreparationNext : ∀ q →
    LearningRecovery.P.RunState q (LearningRecovery.preparation q) tt → Next
  learningPreparationNext q (LearningRecovery.P.running events
    (LearningRecovery.P.E.done (Learn.invalidPreparation failure)) prefix) =
    complete (learned q (Learn.invalidRequest failure))
  learningPreparationNext q (LearningRecovery.P.running events
    (LearningRecovery.P.E.done (Learn.transactionPrepared (Learn.Stage.complete outcome proof))) prefix) =
    complete (learned q (Learn.transacted outcome))
  learningPreparationNext q (LearningRecovery.P.running events
    (LearningRecovery.P.E.done (Learn.transactionPrepared (Learn.Stage.ready tx proposed value))) prefix) =
    preparationFirst (prepareReviewInput q tx proposed value)
  learningPreparationNext q (LearningRecovery.P.running events
    (LearningRecovery.P.E.ask effect continuation) prefix) =
    perform (learningPreparationEffect q effect) (λ reply → preparingLearning q
      (LearningRecovery.P.advance q (LearningRecovery.preparation q) tt
        events effect continuation prefix refl reply))

  next : State → Next
  next (publishingReembed ids material state) = reembedNext ids material state
  next (discardingLearning q tx reason guidance state) = discardLearningNext q tx reason guidance state
  next (correcting fault) = complete (admissionResult fault)
  next (capabilityState (Capability.running events (Capability.E.done result) prefix)) = complete result
  next (capabilityState (Capability.running events (Capability.E.ask () continuation) prefix))
  next (requestState identityValue state) with next state
  ... | complete result = complete result
  ... | perform effect continuation = perform effect (λ reply → requestState identityValue (continuation reply))
  next (defeatState from to weight (DefeatRecovery.Proof.running events
    (DefeatRecovery.Proof.E.done result) prefix)) = complete (mutated result)
  next (defeatState from to weight (DefeatRecovery.Proof.running events
    (DefeatRecovery.Proof.E.ask tt continuation) prefix)) =
    perform (mutationEffect (Mutation.recordDefeat from to weight)) (λ reply → defeatState from to weight
      (DefeatRecovery.Proof.advance from to weight (DefeatRecovery.recovery from to weight) tt
        events tt continuation prefix refl reply))
  next (patternState input (PatternRecovery.running events (PatternRecovery.E.done result) prefix)) = complete (mutated result)
  next (patternState input (PatternRecovery.running events (PatternRecovery.E.ask effect continuation) prefix)) =
    perform (mutationEffect effect) (λ reply → patternState input
      (PatternRecovery.advance patternOperation input events effect continuation prefix refl reply))
  next (preparationState request (PreparationRecovery.running events (PreparationRecovery.E.done result) prefix)) =
    preparationComplete result
  next (preparationState request (PreparationRecovery.running events (PreparationRecovery.E.ask effect continuation) prefix)) =
    preparationExternal effect (λ reply → preparationState request
      (PreparationRecovery.advance preparationOperation request events effect continuation prefix refl reply))
  next (publishingBelief input state) = beliefPublicationNext input state
  next (relationState command admitted (RelationRecovery.Proof.running events (RelationRecovery.Proof.E.done result) prefix)) =
    complete (mutated result)
  next (relationState command admitted (RelationRecovery.Proof.running events (RelationRecovery.Proof.E.ask effect continuation) prefix)) =
    perform (mutationEffect effect) (λ reply → relationState command admitted
      (RelationRecovery.Proof.advance command (RelationRecovery.recovery command) tt events effect continuation prefix refl reply))
  next (readState request (ReadRecovery.running events (ReadRecovery.E.done result) prefix)) = complete (readResult result)
  next (readState request (ReadRecovery.running events (ReadRecovery.E.ask effect continuation) prefix)) =
    perform (readEffect effect) (λ reply → readState request
      (ReadRecovery.advance readOperation request events effect continuation prefix refl reply))
  next (deleteState kind id state) = deletionNext kind id state
  next (standaloneForgetState project state) = projectDeletionNext project state
  next (preparingInference request (InferencePreparationRecovery.running events
    (InferencePreparationRecovery.E.done (Inference.noPublication result)) prefix)) = complete (inferred result)
  next (preparingInference request (InferencePreparationRecovery.running events
    (InferencePreparationRecovery.E.done (Inference.publish (Inference.update writes result successful))) prefix)) =
    posteriorNext writes result successful
      (PosteriorRecovery.R.start writes result successful (PosteriorRecovery.recovery writes result successful) tt)
  next (preparingInference request (InferencePreparationRecovery.running events
    (InferencePreparationRecovery.E.done (Inference.publish (Inference.removeSelection ids))) prefix)) =
    preparationFirst (stopSweepWorkInput ids)
  next (preparingInference request (InferencePreparationRecovery.running events
    (InferencePreparationRecovery.E.ask effect continuation) prefix)) =
    perform (inferencePreparationEffect effect) (λ reply → preparingInference request
      (InferencePreparationRecovery.advance inferencePreparationOperation request events effect continuation prefix refl reply))
  next (publishingPosteriors writes result successful state) = posteriorNext writes result successful state
  next (sweeping ids state) = sweepNext ids state
  next (inferenceQueryState request (InferenceQueryRecovery.running events
    (InferenceQueryRecovery.E.done result) prefix)) = complete (inferred result)
  next (inferenceQueryState request (InferenceQueryRecovery.running events
    (InferenceQueryRecovery.E.ask effect continuation) prefix)) =
    perform (inferenceQueryEffect effect) (λ reply → inferenceQueryState request
      (InferenceQueryRecovery.advance inferenceQueryOperation request events effect continuation prefix refl reply))
  next (groundState request (GroundRecovery.R.running events (GroundRecovery.R.E.done result) prefix)) = complete (grounded result)
  next (groundState request (GroundRecovery.R.running events (GroundRecovery.R.E.ask effect continuation) prefix)) =
    perform (groundEffect effect) (λ reply → groundState request
      (GroundRecovery.R.advance request (GroundRecovery.recovery request) tt events effect continuation prefix refl reply))
  next (evidenceState request state) = evidenceNext request state
  next (publishingDocument path chunks vectors state) = documentPublicationNext path chunks vectors state
  next (clearingDocument path state) = documentClearNext path state
  next (documentQueryState request (DocumentSearchRecovery.running events (DocumentSearchRecovery.E.done result) prefix)) =
    complete (documentQueryResult result)
  next (documentQueryState request (DocumentSearchRecovery.running events (DocumentSearchRecovery.E.ask effect continuation) prefix)) =
    perform (documentQueryEffect effect) (λ reply → documentQueryState request
      (DocumentSearchRecovery.advance documentSearchOperation request events effect continuation prefix refl reply))
  next (preparingLearning q state) = learningPreparationNext q state
  next (publishingLearning q tx proposed value materials state) = learningCommitNext q tx proposed value materials state
  next (queryState request (QueryRecovery.running events (QueryRecovery.E.done result) prefix)) = complete (learningQueryResult result)
  next (queryState request (QueryRecovery.running events (QueryRecovery.E.ask effect continuation) prefix)) =
    perform (queryEffect effect) (λ reply → queryState request
      (QueryRecovery.advance queryOperation request events effect continuation prefix refl reply))
  next (searchState request (SearchRecovery.running events phase prefix)) with searchNext phase in ready
  ... | SearchRecovery.Next.returned result = complete result
  ... | SearchRecovery.Next.perform effect continuation = perform (searchEffect effect) (λ reply →
    searchState request (SearchRecovery.advance searchOperation request events effect continuation prefix ready reply))
  next (contextState input (ContextRecovery.running events phase prefix)) with contextNext phase in ready
  ... | ContextRecovery.Next.returned result = complete result
  ... | ContextRecovery.Next.perform effect continuation = perform (contextEffect effect) (λ reply →
    contextState input (ContextRecovery.advance contextOperation input events effect continuation prefix ready reply))

  groundStart : UUID → UUID → Float → State
  groundStart belief chunk weight with Ground.admitted (Ground.add chunk belief weight)
  ... | false = correcting groundingInput
  ... | true = groundState (Ground.add chunk belief weight)
    (GroundRecovery.R.start (Ground.add chunk belief weight) (GroundRecovery.recovery (Ground.add chunk belief weight)) tt)

  ordinaryRelationStart : (command : Mutation.Statement) → OrdinaryRelation command → State
  ordinaryRelationStart command admitted = relationState command admitted
    (RelationRecovery.Proof.start command (RelationRecovery.recovery command) tt)

  relationStart : UUID → UUID → Relations.Relation → Number → State
  relationStart from to relation weight with Numeric.number weight
  ... | nothing = correcting relationWeight
  ... | just value with GraphNumerics.probability value
  ...   | false = correcting relationWeight
  ...   | true with relation
  ...     | Relations.defeats = defeatState from to weight
    (DefeatRecovery.Proof.start from to weight (DefeatRecovery.recovery from to weight) tt)
  ...     | Relations.supports = ordinaryRelationStart (Mutation.insertEdge from to Relations.supports weight) tt
  ...     | Relations.causes = ordinaryRelationStart (Mutation.insertEdge from to Relations.causes weight) tt
  ...     | Relations.contradicts = ordinaryRelationStart (Mutation.insertEdge from to Relations.contradicts weight) tt

  admittedBeliefStart : BeliefEmbedding.Draft → State
  admittedBeliefStart proposal with BeliefEmbedding.admit embeddingsEnabled proposal in admitted
  ... | just failure = correcting (beliefDecision failure)
  ... | nothing = preparingBelief proposal admitted

  beliefStart : BeliefEmbedding.Draft → State
  beliefStart proposal with BeliefEmbedding.Draft.origin proposal
  ... | nothing = admittedBeliefStart proposal
  ... | just sourceMetadata with Origin.validate sourceMetadata
  ...   | Validation.rejected fault invalid = correcting invalidBeliefOrigin
  ...   | Validation.accepted valid = admittedBeliefStart proposal

  start : Public.Request → State
  start (Public.mutation (Mutation.belief content probability confidence project memory origin passage)) =
    beliefStart (BeliefEmbedding.draft content probability confidence project memory origin passage)
  start (Public.mutation (Mutation.patternNode situation approach success project)) =
    patternState (situation , approach , success , project)
      (PatternRecovery.start patternOperation (situation , approach , success , project))
  start (Public.mutation (Mutation.edge from to relation weight)) = relationStart from to relation weight
  start (Public.read request) = readState request (ReadRecovery.start readOperation request)
  start (Public.delete Deletion.belief id) = beginPreparation (stopBeliefWorkInput id)
  start (Public.delete Deletion.patternNode id) = deleteState Deletion.patternNode id
    (DeleteRecovery.R.start Deletion.patternNode id (DeleteRecovery.recovery Deletion.patternNode id) tt)
  start (Public.deleteProject project) =
    beginPreparation (stopProjectWorkInput project)
  start (Public.inference request@(Inference.propagate id)) = preparingInference request
    (InferencePreparationRecovery.start inferencePreparationOperation request)
  start (Public.inference (Inference.intervention id value)) =
    inferenceQueryState (Inference.interventionView id value)
      (InferenceQueryRecovery.start inferenceQueryOperation (Inference.interventionView id value))
  start (Public.inference request@(Inference.decay project factor)) = preparingInference request
    (InferencePreparationRecovery.start inferencePreparationOperation request)
  start (Public.inference (Inference.contradictions project)) =
    inferenceQueryState (Inference.contradictionsView project)
      (InferenceQueryRecovery.start inferenceQueryOperation (Inference.contradictionsView project))
  start (Public.inference request@(Inference.sweep project threshold grace)) = preparingInference request
    (InferencePreparationRecovery.start inferencePreparationOperation request)
  start (Public.inference request@(Inference.sweepHours project threshold grace)) = preparingInference request
    (InferencePreparationRecovery.start inferencePreparationOperation request)
  start (Public.sweepConfigured project threshold) with retirementGraceHours
  ... | nothing = correcting retirementPolicy
  ... | just hours = preparingInference (Inference.sweepHours project threshold hours)
    (InferencePreparationRecovery.start inferencePreparationOperation (Inference.sweepHours project threshold hours))
  start (Public.relevant query limit project prefer include per) = searchState (searchRequest query limit project prefer include per)
    (SearchRecovery.start searchOperation (searchRequest query limit project prefer include per))
  start (Public.addEvidence belief chunk weight) = groundStart belief chunk weight
  start (Public.removeEvidence belief chunk) = groundState (Ground.remove chunk belief)
    (GroundRecovery.R.start (Ground.remove chunk belief) (GroundRecovery.recovery (Ground.remove chunk belief)) tt)
  start (Public.evidence belief) = evidenceState (oneEvidence belief)
    (EvidenceRecovery.start evidenceOperation (oneEvidence belief))
  start (Public.loadDocument path project) with embeddingsEnabled
  ... | false = correcting documentBackend
  ... | true = canonicalizingDocumentLoad path project
  start (Public.queryDocument query project limit) = documentQueryState (query , project , limit)
    (DocumentSearchRecovery.start documentSearchOperation (query , project , limit))
  start (Public.clearDocument path) = canonicalizingDocumentClear path
  start (Public.learning q) = preparingLearning q
    (LearningRecovery.P.start q (LearningRecovery.preparation q) tt)
  start (Public.learningQuery request) = queryState request (QueryRecovery.start queryOperation request)
  start (Public.learningContext query project limit) = contextState (query , project , limit)
    (ContextRecovery.start contextOperation (query , project , limit))
  start Public.capabilities = capabilityState (Capability.start capabilityOperation tt)
  start Public.reembed = beginPreparation prepareReembedInput

```

## When a remote request may enter an operation

Apply the [identity rule](McpEnvelope.lagda.md) before starting the requested
operation. A tool call to remove a belief without a usable ID must stop at
admission even if the belief exists. Silently executing it could leave the
caller unable to tell whether to retry. Checking again at the application
boundary duplicates a small decision but protects calls that reach this
boundary through a different adapter. Local operations keep their own
entry point. No transport identity is added to the business request.

```agda
  startRequest : Envelope.Identity → Text → JSON.Value → Public.Request → State
  startRequest id name arguments request with Envelope.usable id
  ... | true = requestState id (start request)
  ... | false = correcting requestIdentity

  acceptedRequestKeepsIdentity : ∀ id name arguments request → Envelope.Supported id →
    startRequest id name arguments request ≡ requestState id (start request)
  acceptedRequestKeepsIdentity id name arguments request allowed
    rewrite Envelope.acceptsSupported allowed = refl

  rejectedIdentityStopsBeforeStart : ∀ id name arguments request → Envelope.usable id ≡ false →
    startRequest id name arguments request ≡ correcting requestIdentity
  rejectedIdentityStopsBeforeStart id name arguments request refused
    rewrite refused = refl

  Event = Σ Effect Reply

  data Runs : State → List Event → Result → Set where
    returned : ∀ state result → next state ≡ complete result → Runs state [] result
    replied : ∀ state effect continuation reply events result →
      next state ≡ perform effect continuation → Runs (continuation reply) events result →
      Runs state ((effect , reply) ∷ events) result

  Ordinary : Effect → Set
  Ordinary _ = ⊥

  ForgetStaging : Forget.Effect → Set
  ForgetStaging (Forget.learning (Forget.T.read tx)) = ⊥
  ForgetStaging (Forget.learning (Forget.T.commit tx)) = ⊥
  ForgetStaging effect = ⊤

```

An effect log alone can show that a command was issued. To reason about storage we
need the state before the command and the state its reply permits. `RequestStep`
adds those worlds. `GuardedRuns` carries them across successive replies. Read
`correctionHasNoEffects` as a constraint on the correction path, separate from
rollback after work has started.

```agda
  data RequestStep : (effect : Effect) → State → Reply effect → Store.World → Store.World → Set where
    deletionBegins : ∀ {state reply before} →
      RequestStep (deleteEffect (Delete.T.begin database)) state reply before before
    documentClearBegins : ∀ {state reply before} →
      RequestStep (documentClearEffect (Document.T.begin database)) state reply before before
    sweepBegins : ∀ {state reply before} →
      RequestStep (sweepEffect (Sweep.S.begin database)) state reply before before
    reembeddingNeedsInput : ∀ {state reason guidance before} →
      RequestStep reembedPreparationEffect state (Reembedding.needsInput reason guidance) before before
    reembeddingPrepared : ∀ {state ids material before} → Reembedding.Selection ids (snapshot before) → Reembedding.SourcesMatch material before →
      RequestStep reembedPreparationEffect state (Reembedding.ready ids material) before before
    reembeddingCommit : ∀ {state ids material reply before after} →
      (reply ≡ inj₂ DB.committed → Reembedding.Restoration ids (snapshot before) (snapshot after)) →
      Reembed.Atomic ids material before tt reply after →
      RequestStep (reembedCommitEffect ids material) state reply before after
    beliefWorkRevoked : ∀ {state id before} → RequestStep (revokeBeliefWork id) state tt before before
    projectWorkRevoked : ∀ {state project before} → RequestStep (revokeProjectWork project) state tt before before
    documentWorkRevoked : ∀ {state path before} → RequestStep (revokeDocumentWork path) state tt before before
    selectionWorkRevoked : ∀ {state ids before} → RequestStep (revokeSelectionWork ids) state tt before before
    materialPreparationNeedsInput : ∀ {state q tx proposed value reason guidance before} →
      RequestStep (learningMaterialEffect q tx proposed value) state (materialNeedsInput reason guidance) before before
    materialPreparationReady : ∀ {state q tx proposed value materials before} →
      ReviewMaterial.Complete before (record before { learning = proposed }) materials →
      RequestStep (learningMaterialEffect q tx proposed value) state (materialReady materials) before before
    discardedPrivateLearning : ∀ {state q tx cleanup before} →
      RequestStep (learningDiscardEffect q tx) state cleanup before before
    underRequest : ∀ {identity state effect reply before after} → RequestStep effect state reply before after →
      RequestStep effect (requestState identity state) reply before after
    preparedDocumentPublication : ∀ {request events path chunks vectors prefix reply before after} →
      DocumentReplaceRecovery.Atomic path chunks vectors before (Document.T.begin database) reply after →
      RequestStep (documentPublicationEffect (Document.T.begin database)) (preparationState request (PreparationRecovery.running events
        (PreparationRecovery.E.done (embedDocumentInput path chunks , inj₂ vectors)) prefix)) reply before after
    preparedDocumentClear : ∀ {request events path resolution prefix reply before after} →
      DocumentClearRecovery.Atomic (clearDocumentPath path resolution) before (Document.T.begin database) reply after →
      RequestStep (documentClearEffect (Document.T.begin database)) (preparationState request (PreparationRecovery.running events
        (PreparationRecovery.E.done (canonicalClearInput path , resolution)) prefix)) reply before after
    learningPreparationRead : ∀ {q state effect reply before after} →
      LearningRecovery.PreparationAtomic q before effect reply after →
      RequestStep (learningPreparationEffect q effect) state reply before after
    learningCommitStep : ∀ {state q tx proposed value materials reply before after} →
      LearningRecovery.Commit.Atomic q tx proposed value materials before tt reply after →
      RequestStep (learningCommitEffect q tx proposed value materials) state reply before after
    preparedPosteriorStep : ∀ {request writes result successful events prefix reply before after} →
      PosteriorRecovery.Atomic writes result successful before tt reply after →
      RequestStep (inferenceEffect (Inference.persistBeta writes)) (preparingInference request (InferencePreparationRecovery.running events
        (InferencePreparationRecovery.E.done (Inference.publish (Inference.update writes result successful))) prefix)) reply before after
    preparedSweepStep : ∀ {request ids events prefix reply before after} →
      Sweep.Certified.Atomic ids before (Sweep.S.begin database) reply after →
      RequestStep (sweepEffect (Sweep.S.begin database)) (preparingInference request (InferencePreparationRecovery.running events
        (InferencePreparationRecovery.E.done (Inference.publish (Inference.removeSelection ids))) prefix)) reply before after
    posteriorStep : ∀ {writes result successful events continuation prefix reply before after} →
      PosteriorRecovery.Atomic writes result successful before tt reply after →
      RequestStep (inferenceEffect (Inference.persistBeta writes)) (publishingPosteriors writes result successful
        (PosteriorRecovery.R.running {writes = writes} {result = result} {successful = successful} events
          (PosteriorRecovery.R.E.ask {writes = writes} {result = result} {successful = successful} tt continuation) prefix)) reply before after
    sweepStep : ∀ {ids events effect continuation prefix reply before after} →
      Sweep.Certified.Atomic ids before effect reply after →
      RequestStep (sweepEffect effect) (sweeping ids (Sweep.Certified.R.running {ids = ids} events
        (Sweep.S.E.ask effect continuation) prefix)) reply before after
    deletionStep : ∀ {kind id events effect continuation prefix reply before after} →
      DeleteRecovery.Atomic kind id before effect reply after →
      RequestStep (deleteEffect effect) (deleteState kind id (DeleteRecovery.R.running {kind = kind} {id = id} events
        (Delete.T.E.ask effect continuation) prefix)) reply before after
    groundingStep : ∀ {request events effect continuation prefix reply before after} →
      GroundRecovery.Atomic request before effect reply after →
      RequestStep (groundEffect effect) (groundState request (GroundRecovery.R.running {request = request} events
        (Grounding.T.E.ask effect continuation) prefix)) reply before after
    documentClearStep : ∀ {path events effect continuation prefix reply before after} →
      DocumentClearRecovery.Atomic path before effect reply after →
      RequestStep (documentClearEffect effect) (clearingDocument path (DocumentClearRecovery.R.running {path = path} events
        (Document.T.E.ask effect continuation) prefix)) reply before after
    documentPublicationStep : ∀ {path chunks vectors events effect continuation prefix reply before after} →
      DocumentReplaceRecovery.Atomic path chunks vectors before effect reply after →
      RequestStep (documentPublicationEffect effect) (publishingDocument path chunks vectors
        (DocumentReplaceRecovery.R.running {path = path} {chunks = chunks} {vectors = vectors} events
          (Document.T.E.ask effect continuation) prefix)) reply before after
    canonicalDocumentRead : ∀ {state path reply before} →
      RequestStep (documentEffect (Document.canonicalize path)) state reply before before
    documentFileRead : ∀ {state path reply before} →
      RequestStep (documentEffect (Document.readUTF8 path)) state reply before before
    documentEmbeddingRead : ∀ {state texts reply before} →
      RequestStep (documentEffect (Document.embed texts)) state reply before before
    other : ∀ {state effect reply before after} → Ordinary effect →
      RequestStep effect state reply before after
    graphRead : ∀ {state effect reply before} →
      graphObserved before effect reply →
      RequestStep (readEffect effect) state reply before before
    learningRead : ∀ {state effect reply before} →
      queryObserved before effect reply →
      RequestStep (queryEffect effect) state reply before before
    evidenceRead : ∀ {state effect reply before} →
      Evidence.Observed before effect reply →
      RequestStep (evidenceEffect effect) state reply before before
    documentSearchRead : ∀ {state effect reply before} →
      DocumentQuery.Observed documentDistance before effect reply →
      RequestStep (documentQueryEffect effect) state reply before before
    searchRead : ∀ {state effect reply before} →
      searchObserved before effect reply →
      RequestStep (searchEffect effect) state reply before before
    contextRead : ∀ {state effect reply before} →
      contextObserved before effect reply →
      RequestStep (contextEffect effect) state reply before before
    inferenceQueryRead : ∀ {state effect reply before} →
      inferenceObserved before effect reply →
      RequestStep (inferenceQueryEffect effect) state reply before before
    inferencePreparationRead : ∀ {state effect reply before} →
      inferenceObserved before effect reply →
      RequestStep (inferencePreparationEffect effect) state reply before before
    relationFailed : ∀ {state command detail before} →
      OrdinaryRelation command →
      RequestStep (mutationEffect (Mutation.statement command)) state (inj₁ detail) before before
    relationPublished : ∀ {state command receipt before after} →
      OrdinaryRelation command → Mutation.StatementReceipt command before receipt after →
      RequestStep (mutationEffect (Mutation.statement command)) state (inj₂ receipt) before after
    defeatFailed : ∀ {state from to weight detail before} →
      RequestStep (mutationEffect (Mutation.recordDefeat from to weight)) state (inj₁ detail) before before
    defeatPublished : ∀ {state from to weight receipt before after} →
      Mutation.DefeatReceipt from to weight before receipt after →
      RequestStep (mutationEffect (Mutation.recordDefeat from to weight)) state (inj₂ receipt) before after
    beliefPreparationNeedsInput : ∀ {state proposal reason guidance before} →
      RequestStep (mutationEffect (Mutation.embedding (BeliefEmbedding.prepare proposal))) state
        (BeliefEmbedding.askUser reason guidance) before before
    beliefPreparationReady : ∀ {state proposal material before} →
      BeliefEmbedding.Prepared.supportingPassage material ∈ Store.World.chunks before →
      RequestStep (mutationEffect (Mutation.embedding (BeliefEmbedding.prepare proposal))) state
        (BeliefEmbedding.ready material) before before
    beliefPublicationFailed : ∀ {state proposal material error before} →
      RequestStep (mutationEffect (Mutation.embedding (BeliefEmbedding.publish proposal material))) state
        (inj₁ error) before before
    beliefPublicationSucceeded : ∀ {state proposal material belief before after} →
      BeliefPublished proposal material belief before after →
      RequestStep (mutationEffect (Mutation.embedding (BeliefEmbedding.publish proposal material))) state
        (inj₂ belief) before after
    patternPublicationFailed : ∀ {state situation approach success project error before} →
      RequestStep (mutationEffect (Mutation.createPattern situation approach success project)) state
        (inj₁ error) before before
    patternPublicationSucceeded : ∀ {state situation approach success project patternValue before after} →
      PatternPublished situation approach success project patternValue before after →
      RequestStep (mutationEffect (Mutation.createPattern situation approach success project)) state
        (inj₂ patternValue) before after
    staging : ∀ {state effect reply before} → ForgetStaging effect →
      RequestStep (forgetEffect effect) state reply before before
    readFailed : ∀ {state tx failure before} →
      RequestStep (forgetEffect (Forget.learning (Forget.T.read tx))) state (inj₁ failure) before before
    readWorld : ∀ {state tx before} →
      RequestStep (forgetEffect (Forget.learning (Forget.T.read tx))) state (inj₂ before) before before
    committedCertifiedDeletion : ∀ {project events tx continuation prefix reply before after} →
      events ≡
        (Forget.learning (Forget.T.begin database) , inj₂ tx) ∷
        (Forget.learning (Forget.T.acquire tx SharedLock.learningKey) , inj₂ tt) ∷
        (Forget.learning (Forget.T.read tx) , inj₂ before) ∷
        (Forget.learning (Forget.T.write tx (Forget.outcome project before)) , inj₂ tt) ∷ [] →
      Forget.Commit project before (Forget.T.receipt reply) after →
      RequestStep
        (forgetEffect (Forget.learning (Forget.T.commit tx))) (standaloneForgetState project (Standalone.R.running events
          (Forget.E.ask (Forget.learning (Forget.T.commit tx)) continuation) prefix)) reply before after
    committedCertifiedRequestDeletion : ∀ {identityValue project events tx continuation prefix reply before after} →
      events ≡
        (Forget.learning (Forget.T.begin database) , inj₂ tx) ∷
        (Forget.learning (Forget.T.acquire tx SharedLock.learningKey) , inj₂ tt) ∷
        (Forget.learning (Forget.T.read tx) , inj₂ before) ∷
        (Forget.learning (Forget.T.write tx (Forget.outcome project before)) , inj₂ tt) ∷ [] →
      Forget.Commit project before (Forget.T.receipt reply) after →
      RequestStep
        (forgetEffect (Forget.learning (Forget.T.commit tx))) (requestState identityValue (standaloneForgetState project (Standalone.R.running events
          (Forget.E.ask (Forget.learning (Forget.T.commit tx)) continuation) prefix))) reply before after

  -- Preparatory and failed-publication store preservation is required by the
  -- registered operation certificates above; transport receipts do not replace
  -- those obligations with a second, independent recovery policy.

  data GuardedRuns : State → Store.World → List Event → Store.World → Result → Set where
    returned : ∀ state store result → next state ≡ complete result → GuardedRuns state store [] store result
    replied : ∀ state effect continuation reply before middle events after result →
      next state ≡ perform effect continuation → RequestStep effect state reply before middle →
      GuardedRuns (continuation reply) middle events after result →
      GuardedRuns state before ((effect , reply) ∷ events) after result

  guardedExecution : ∀ {state before events after result} → GuardedRuns state before events after result → Runs state events result
  guardedExecution (returned state store result done) = returned state result done
  guardedExecution (replied state effect continuation reply before middle events after result nextStep receipt rest) =
    replied state effect continuation reply events result nextStep (guardedExecution rest)

  data Prefix : State → List Event → State → Set where
    stopped : ∀ state → Prefix state [] state
    replied : ∀ state effect continuation reply events residual →
      next state ≡ perform effect continuation → Prefix (continuation reply) events residual →
      Prefix state ((effect , reply) ∷ events) residual

  correctionHasNoEffects : ∀ fault events observed → Runs (correcting fault) events observed →
    events ≡ [] × observed ≡ admissionResult fault
  correctionHasNoEffects fault events observed (returned state result₁ refl) = refl , refl
```
