# Can every registered operation finish for the right reason?

Consider a scoped search with citations. A successful ranking is only
part of the promised result. Each requested evidence lookup must be
accounted for, including the possibility that the last lookup fails.
A proof about the graph alone would miss that failure. A proof about
the final return alone could overlook an endless traversal.

We fix the search request, the retrieval rules and the evidence script
before inspecting the registration. `Walk` supplies induction for the
graph. `citations` uses structural induction for the remaining script.
The same argument covers empty results and a disabled evidence option.

```agda
{-# OPTIONS --safe #-}
module Mimir.OperationLaws where

open import Data.Bool using (true; false)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.List
import Mimir.CandidateGraph as G
import Mimir.ApplicationProtocol as A
import Mimir.RetrievalProgress as Growth
import Mimir.RetrievalProtocol as R
import Mimir.EvidenceRead as Evidence
import Mimir.LearningContextProtocol as C
import Mimir.LearningContext as LC
import Mimir.GraphReadProtocol as Read
import Mimir.InferenceProtocol as Inference
import Mimir.DocumentQuery as DocumentQuery
import Mimir.LearningQueryProtocol as Query
import Mimir.LearningCapabilities as Capabilities

module Check (environment : A.Environment) where
  open A.Environment environment
  open A.Run environment
  module S = SearchRecovery
  module L = ContextRecovery

  searchAllows : S.Allowance
  searchAllows n (retrieval s) = Growth.allowed n s
  searchAllows n (evidence _) = λ _ m → n ≡ m

  Search = S.FinitePlan searchNext searchAllows

  citations : ∀ n context status program s →
    searchNext s ≡ evidenceSearchNext context status program → Search n s
  citations n c status (Evidence.E.done (inj₁ msg)) s eq = S.leaf eq
  citations n c status (Evidence.E.done (inj₂ bs)) s eq = S.leaf eq
  citations n c status (Evidence.E.ask e k) s eq =
    S.branch eq λ x m _ → citations m c status (k x) _ refl

  module Find (q : SearchRequest) where
    open SearchRequest q
    P = λ include n s → Search n (retrieving include evidencePerBelief s)

    ranked : ∀ include per n result → Search n (retrieving include per (R.finished result))
    ranked false per n result = S.leaf refl
    ranked true per n result = citations n (R.Report.context result) (R.Report.semanticSearch result)
      (Evidence.many per (R.Report.beliefs result)) _ refl

    step : ∀ include {s n} → Growth.Active s →
      (∀ x m → Growth.allowed n s x m → P include m (Retrieve.advance s x)) → P include n s
    step false Growth.overlayRead more = S.branch refl more
    step true Growth.overlayRead more = S.branch refl more
    step false Growth.beliefRead more = S.branch refl more
    step true Growth.beliefRead more = S.branch refl more
    step false Growth.embeddingRead more = S.branch refl more
    step false Growth.refreshOverlayRead more = S.branch refl more
    step false Growth.refreshRowsRead more = S.branch refl more
    step true Growth.embeddingRead more = S.branch refl more
    step true Growth.refreshOverlayRead more = S.branch refl more
    step true Growth.refreshRowsRead more = S.branch refl more
    step false Growth.vectorRead more = S.branch refl more
    step true Growth.vectorRead more = S.branch refl more
    step false Growth.closureRead more = S.branch refl more
    step true Growth.closureRead more = S.branch refl more
    step false Growth.neighborRead more = S.branch refl more
    step true Growth.neighborRead more = S.branch refl more

    failure : ∀ include n msg → P include n (R.failed msg)
    failure true n msg = S.leaf refl
    failure false n msg = S.leaf refl

    module Proof = Growth.Walk unicode (P includeEvidence) (ranked includeEvidence evidencePerBelief)
      (failure includeEvidence) (step includeEvidence)
    requestValue = R.request query limit project prefer embeddingsEnabled
    first = retrieving includeEvidence evidencePerBelief (R.overlay requestValue)
    finite : ∀ n → Search n first
    finite n = Proof.begin n requestValue
```

## A different continuation for learning context

After retrieval, context asks for matching procedures and then their
assessment groups. It must report an invalid assessment separately
from a database error. Skipping either read could turn missing evidence
into an apparently complete result. A rejected request ends before
the first read. Only the retrieval part can add more graph work.

```agda
  contextAllows : L.Allowance
  contextAllows n (C.retrieving _ s) = Growth.allowed n s
  contextAllows n _ = λ _ m → n ≡ m

  ContextPlan = L.FinitePlan contextNext contextAllows

  assessments : ∀ n q bs ps vs → ContextPlan n (LearningContext.finishAssessments q bs ps vs)
  assessments n q bs ps vs with C.validAssessments (LC.Assessments.values vs)
  ... | true = L.leaf refl
  ... | false = L.leaf refl

  patterns : ∀ n q bs → ContextPlan n (C.patternResults q bs)
  patterns n q bs = L.branch refl λ
    { (inj₁ msg) m _ → L.leaf refl
    ; (inj₂ ps) m _ → L.branch refl λ
      { (inj₁ msg) j _ → L.leaf refl
      ; (inj₂ values) j _ → assessments j q bs (C.selectPatterns unicode q ps)
        (LC.assessmentPage A.databaseTextBefore (C.Request.project q)
          (Data.List.map G.BeliefValues.identity (R.Report.beliefs bs)) values) } }

  module LearnContext (q : C.Request) where
    P = λ n s → ContextPlan n (LearningContext.afterRetrieval q s)

    step : ∀ {s n} → Growth.Active s →
      (∀ x m → Growth.allowed n s x m → P m (Retrieve.advance s x)) → P n s
    step Growth.overlayRead more = L.branch refl more
    step Growth.beliefRead more = L.branch refl more
    step Growth.embeddingRead more = L.branch refl more
    step Growth.refreshOverlayRead more = L.branch refl more
    step Growth.refreshRowsRead more = L.branch refl more
    step Growth.vectorRead more = L.branch refl more
    step Growth.closureRead more = L.branch refl more
    step Growth.neighborRead more = L.branch refl more

    module Proof = Growth.Walk unicode P (λ n → patterns n q) (λ _ _ → L.leaf refl) step

    finite : ∀ n → ContextPlan n (LearningContext.begin q)
    finite n with LC.admitted (C.Request.project q) (C.Request.limit q)
    ... | false = L.leaf refl
    ... | true = Proof.begin n (R.request (C.Request.context q) (C.Request.limit q)
      (just (C.Request.project q)) nothing (C.Request.embeddingsEnabled q))

  contextRequest : ContextInput → C.Request
  contextRequest (q , project , limit) = C.contextRequest q project limit embeddingsEnabled
```

## Binding the five laws to each operation

`Required` chooses the domain program by request. For example, a
deletion must run the deletion plan for the requested kind and identity.
A receipt from a sweep would say nothing about that obligation. For
a document replacement, the path, chunks and vectors all enter the
plan. The publication and discard branches of learning have distinct
contracts even though both close a transaction.

A preparation phase can succeed by returning a decision that rejects
the caller's proposed change. That decision is the promised output
of preparation. It does not count as a successful publication. A
commit whose outcome is unknown cannot supply proof of rollback.
The recovery law covers confirmed failures and interruptions with
the specified crash relation. The caller must resolve uncertain
publication through the corresponding readback protocol before
claiming a fresh attempt is safe.

For every input the registration must start at the stated program and
use its exact decisions. `proved` constructs the five laws from those
equalities and the termination argument. In particular, a machine that
returns an immediate error in place of a read cannot satisfy the entry
and transition equations. These equalities compare the dispatcher to
the domain rules. They do not verify the database driver or Rust
compiler.

```agda
  documents : DocumentSearch → DocumentSearchRecovery.E.Script DocumentQuery.Result
  documents (query , project , limit) = DocumentQuery.start embeddingsEnabled query limit project

  Required : OperationRequest → Set
  Required (reembeddingPhase ids material) =
    Reembed.R.Laws ids material (operation (reembeddingPhase ids material)) tt
      (Reembed.Proof.program ids material tt)
      (Reembed.R.scriptStep ids material) (Reembed.R.unrestricted ids material)
  Required (learningDiscardPhase q tx reason guidance) =
    LearningDiscard.R.Laws q tx reason guidance (operation (learningDiscardPhase q tx reason guidance)) tt
      (LearningDiscard.program q tx reason guidance)
      (LearningDiscard.R.scriptStep q tx reason guidance) (LearningDiscard.R.unrestricted q tx reason guidance)
  Required capabilityPhase =
    Capability.Laws (operation capabilityPhase) tt
      (Capability.E.done (capabilitiesResult (Capabilities.capabilities 5 1 true true true true)))
      Capability.scriptStep Capability.unrestricted
  Required (defeatPhase from to weight) =
    DefeatRecovery.Proof.Laws from to weight (operation (defeatPhase from to weight)) tt
      (DefeatRecovery.Certified.program from to weight tt)
      (DefeatRecovery.Proof.scriptStep from to weight) (DefeatRecovery.Proof.unrestricted from to weight)
  Required (patternPhase input) =
    PatternRecovery.Laws (operation (patternPhase input)) input
      (patternProgram input)
      PatternRecovery.scriptStep PatternRecovery.unrestricted
  Required (preparationPhase request) =
    PreparationRecovery.Laws (operation (preparationPhase request)) request
      (preparationProgram request)
      PreparationRecovery.scriptStep PreparationRecovery.unrestricted
  Required (beliefPhase input) =
    BeliefRecovery.Laws (operation (beliefPhase input)) input
      (BeliefProof.program input)
      BeliefRecovery.scriptStep BeliefRecovery.unrestricted
  Required (relationPhase command admitted) =
    RelationRecovery.Proof.Laws command (operation (relationPhase command admitted)) tt
      (RelationRecovery.program command)
      (RelationRecovery.Proof.scriptStep command) (RelationRecovery.Proof.unrestricted command)
  Required (readPhase request) =
    ReadRecovery.Laws (operation (readPhase request)) request
      (Read.start request)
      ReadRecovery.scriptStep ReadRecovery.unrestricted
  Required (deletePhase kind id) =
    DeleteRecovery.R.Laws kind id (operation (deletePhase kind id)) tt
      (Delete.T.Plan.start (Delete.delete kind id))
      (DeleteRecovery.R.scriptStep kind id) (DeleteRecovery.R.unrestricted kind id)
  Required (forgetPhase project) =
    Standalone.R.Laws project (operation (forgetPhase project)) tt
      (Forget.start project)
      (Standalone.R.scriptStep project) (Standalone.R.unrestricted project)
  Required (inferencePreparationPhase request) =
    InferencePreparationRecovery.Laws (operation (inferencePreparationPhase request)) request
      (Inference.prepareRequest request)
      InferencePreparationRecovery.scriptStep InferencePreparationRecovery.unrestricted
  Required (posteriorPhase writes result successful) =
    PosteriorRecovery.R.Laws writes result successful (operation (posteriorPhase writes result successful)) tt
      (PosteriorRecovery.Certified.program writes result successful tt)
      (PosteriorRecovery.R.scriptStep writes result successful) (PosteriorRecovery.R.unrestricted writes result successful)
  Required (sweepPhase ids) =
    Sweep.Certified.R.Laws ids (operation (sweepPhase ids)) tt
      (Sweep.S.Plan.start (Sweep.plan ids))
      (Sweep.Certified.R.scriptStep ids) (Sweep.Certified.R.unrestricted ids)
  Required (inferenceQueryPhase request) =
    InferenceQueryRecovery.Laws (operation (inferenceQueryPhase request)) request
      (Inference.readStart request)
      InferenceQueryRecovery.scriptStep InferenceQueryRecovery.unrestricted
  Required (groundPhase request) =
    GroundRecovery.R.Laws request (operation (groundPhase request)) tt
      (Grounding.T.Plan.start (Grounding.plan request))
      (GroundRecovery.R.scriptStep request) (GroundRecovery.R.unrestricted request)
  Required (evidencePhase request) =
    EvidenceRecovery.Laws (operation (evidencePhase request)) request
      (evidenceProgram request)
      EvidenceRecovery.scriptStep EvidenceRecovery.unrestricted
  Required (documentPublicationPhase path chunks vectors) =
    DocumentReplaceRecovery.R.Laws path chunks vectors (operation (documentPublicationPhase path chunks vectors)) tt
      (Document.T.Plan.start (Document.replacePlan path chunks vectors))
      (DocumentReplaceRecovery.R.scriptStep path chunks vectors) (DocumentReplaceRecovery.R.unrestricted path chunks vectors)
  Required (documentClearPhase path) =
    DocumentClearRecovery.R.Laws path (operation (documentClearPhase path)) tt
      (Document.T.Plan.start (Document.clearPlan path))
      (DocumentClearRecovery.R.scriptStep path) (DocumentClearRecovery.R.unrestricted path)
  Required (documentQueryPhase request) =
    DocumentSearchRecovery.Laws (operation (documentQueryPhase request)) request
      (documents request)
      DocumentSearchRecovery.scriptStep DocumentSearchRecovery.unrestricted
  Required (learningPreparationPhase q) =
    LearningRecovery.P.Laws q (operation (learningPreparationPhase q)) tt
      (Learn.prepare q)
      (LearningRecovery.P.scriptStep q) (LearningRecovery.P.unrestricted q)
  Required (learningPublicationPhase q tx proposed value materials) =
    LearningRecovery.Commit.R.Laws q tx proposed value materials (operation (learningPublicationPhase q tx proposed value materials)) tt
      (LearningRecovery.Commit.Certified.program q tx proposed value materials tt)
      (LearningRecovery.Commit.R.scriptStep q tx proposed value materials) (LearningRecovery.Commit.R.unrestricted q tx proposed value materials)
  Required (queryPhase request) =
    QueryRecovery.Laws (operation (queryPhase request)) request
      (Query.start request)
      QueryRecovery.scriptStep QueryRecovery.unrestricted
  Required (searchPhase request) =
    S.Laws (operation (searchPhase request)) request (Find.first request) searchNext searchAllows
  Required (contextPhase input) =
    L.Laws (operation (contextPhase input)) input
      (LearningContext.begin (contextRequest input)) contextNext contextAllows

  proved : ∀ request → Required request
  proved (reembeddingPhase ids material) =
    Reembed.R.scriptLaws ids material (operation (reembeddingPhase ids material)) tt _ refl
  proved (learningDiscardPhase q tx reason guidance) =
    LearningDiscard.R.scriptLaws q tx reason guidance (operation (learningDiscardPhase q tx reason guidance)) tt _ refl
  proved capabilityPhase =
    Capability.scriptLaws (operation capabilityPhase) tt _ refl
  proved (defeatPhase from to weight) =
    DefeatRecovery.Proof.scriptLaws from to weight (operation (defeatPhase from to weight)) tt _ refl
  proved (patternPhase input) =
    PatternRecovery.scriptLaws (operation (patternPhase input)) input _ refl
  proved (preparationPhase request) =
    PreparationRecovery.scriptLaws (operation (preparationPhase request)) request _ refl
  proved (beliefPhase input) =
    BeliefRecovery.scriptLaws (operation (beliefPhase input)) input _ refl
  proved (relationPhase command admitted) =
    RelationRecovery.Proof.scriptLaws command (operation (relationPhase command admitted)) tt _ refl
  proved (readPhase request) =
    ReadRecovery.scriptLaws (operation (readPhase request)) request _ refl
  proved (deletePhase kind id) =
    DeleteRecovery.R.scriptLaws kind id (operation (deletePhase kind id)) tt _ refl
  proved (forgetPhase project) =
    Standalone.R.scriptLaws project (operation (forgetPhase project)) tt _ refl
  proved (inferencePreparationPhase request) =
    InferencePreparationRecovery.scriptLaws (operation (inferencePreparationPhase request)) request _ refl
  proved (posteriorPhase writes result successful) =
    PosteriorRecovery.R.scriptLaws writes result successful (operation (posteriorPhase writes result successful)) tt _ refl
  proved (sweepPhase ids) =
    Sweep.Certified.R.scriptLaws ids (operation (sweepPhase ids)) tt _ refl
  proved (inferenceQueryPhase request) =
    InferenceQueryRecovery.scriptLaws (operation (inferenceQueryPhase request)) request _ refl
  proved (groundPhase request) =
    GroundRecovery.R.scriptLaws request (operation (groundPhase request)) tt _ refl
  proved (evidencePhase request) =
    EvidenceRecovery.scriptLaws (operation (evidencePhase request)) request _ refl
  proved (documentPublicationPhase path chunks vectors) =
    DocumentReplaceRecovery.R.scriptLaws path chunks vectors (operation (documentPublicationPhase path chunks vectors)) tt _ refl
  proved (documentClearPhase path) =
    DocumentClearRecovery.R.scriptLaws path (operation (documentClearPhase path)) tt _ refl
  proved (documentQueryPhase request) =
    DocumentSearchRecovery.scriptLaws (operation (documentQueryPhase request)) request _ refl
  proved (learningPreparationPhase q) =
    LearningRecovery.P.scriptLaws q (operation (learningPreparationPhase q)) tt _ refl
  proved (learningPublicationPhase q tx proposed value materials) =
    LearningRecovery.Commit.R.scriptLaws q tx proposed value materials (operation (learningPublicationPhase q tx proposed value materials)) tt _ refl
  proved (queryPhase request) =
    QueryRecovery.scriptLaws (operation (queryPhase request)) request _ refl
  proved (searchPhase request) = record
    { entry = refl ; transition = refl ; finite = Find.finite request }
  proved (contextPhase input@(q , project , limit)) = record
    { entry = refl ; transition = refl ; finite = LearnContext.finite (contextRequest input) }
```
