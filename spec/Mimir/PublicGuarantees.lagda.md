# Can a caller bypass the proof?

The command line, hooks, and MCP expose different presentations of the
same request. A successful call must identify a search in the history.
For example, adding citations to a result must leave its list of belief
identities in the same order. A learning context that contains no beliefs
still reports the outcome of its search. Require the vector submitted to
the database and the identities it scored to come from that very call.

One observation is insufficient for a sequence of requests. Keep the
same service history across rounds. A local protocol derivation can
explain an effect, but only a sequence of service steps constitutes a
whole execution. The theorem below quantifies over that sequence. No
premise supplies correctness of its results, eventual repair or a passing
replay. Checking that a benchmark was actually exercised is a separate
obligation for the release.

```agda
{-# OPTIONS --safe #-}
module Mimir.PublicGuarantees where
open import Mimir.Purpose
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _+_; _*_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive)
open import Data.List using (List; []; _∷_; length; map; filterᵇ; take)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing; Maybe)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; subst)
open import Mimir.UUIDGroups using (UUID)
import Mimir.ApplicationStore as S
import Mimir.RetrievalRanking as R
import Mimir.RetrievalProtocol as Q
import Mimir.LearningStore as L
import Mimir.ReviewLedger as J
import Mimir.ReviewSchema as V
import Mimir.CandidateGraph as G
import Mimir.ReviewEdges as E

import Mimir.IndexAudit as I
import Mimir.ServiceQueue as Jobs
import Mimir.CandidateRegistry as Registry
import Mimir.LearningCandidates as LC
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Mimir.ServiceExecution as Service
import Mimir.ApplicationProtocol as AP
import Mimir.PublicRequest as P
import Mimir.LearningContextProtocol as Context
import Mimir.EvidenceRead as Evidence
import Mimir.ReadProgram as Read
import Mimir.Workload as Test
import Mimir.ReleaseEvidence as Release
import Mimir.Execution as Flow
module Run = Service.ServiceExecution

everyExecution : ∀ {p order} (run : Service.ServiceExecution p order) →
  ApplicationCorrectness p (Run.h run)
everyExecution run = Run.correct run

-- The external inputs need not be good. In the rejection branch
-- even a full replay of this program cannot establish the target.
module Decision {p : Standard} {order : Read.Order} (ticks : ℕ → Flow.Tick p order) where
  module Machine = Flow.Machine ticks
  module Grade = Test.Fixed p order

  decide : ∀ (queues : ∀ n → Machine.Inbox n)
    (program : ∀ n → Machine.Stream.Schedule.Round queues n) →
    Grade.Inputs →
    (Grade.Failed (Standard.corpus p) × ¬ Evaluation p Machine.h) ⊎
    ApplicationCorrectness p Machine.h
  decide queues program input with Grade.admit input
  ... | inj₁ bad = inj₁ (bad , Machine.Stream.Run.rejected queues program input bad)
  ... | inj₂ profile = inj₂ (Machine.Stream.Run.correct queues program profile)

module Replies (e : AP.Environment) where
  module Call = Service.Call e
  module A = AP.Run e using (relevantResult; groundedResult; contextResult)
  module Bnd = Service.Bound

  Visible : Frame → List (AP.Run.Event e) → Q.Request → List Belief → Q.SemanticStatus → Set
  Visible f es r bs status = Σ Search λ a →
    a ∈ Frame.searches f × Search.request a ≡ r × Search.scored a ≡ Call.scores es ×
    Call.output (Search.queryReceipt a) ≡ Call.vector es ×
    Search.returned a ≡ ids bs × Search.status a ≡ Service.tag status

  expose : ∀ {f es r bs status} → Call.Answer f es r bs status → Visible f es r bs status
  expose (a , eq , req , scores , vector , result , tag) =
    a , subst (a ∈_) (sym eq) (here refl) , req , scores , vector , result , tag

  relevant : ∀ {text k scope pref cite per start w es t result}
    (call : Service.Bound e (P.relevant text k scope pref cite per) start w es t (A.relevantResult result)) →
    Visible (Bnd.Live.h call (Bnd.round call)) es
      (Q.request text k scope pref (AP.Environment.embeddingsEnabled e))
      (Q.Report.beliefs result) (Q.Report.semanticSearch result)
  relevant {es = es} {result = result} call = expose
    {f = Bnd.Live.h call (Bnd.round call)} {es = es}
    {bs = Q.Report.beliefs result} {status = Q.Report.semanticSearch result} (Bnd.observed call)

  grounded : ∀ {text k scope pref cite per start w es t result}
    (call : Service.Bound e (P.relevant text k scope pref cite per) start w es t (A.groundedResult (inj₂ result))) →
    Visible (Bnd.Live.h call (Bnd.round call)) es
      (Q.request text k scope pref (AP.Environment.embeddingsEnabled e))
      (map Evidence.Grounded.belief (Q.Report.beliefs result)) (Q.Report.semanticSearch result)
  grounded {es = es} {result = result} call = expose
    {f = Bnd.Live.h call (Bnd.round call)} {es = es}
    {bs = map Evidence.Grounded.belief (Q.Report.beliefs result)} {status = Q.Report.semanticSearch result} (Bnd.observed call)

  context : ∀ {text project k start w es t result}
    (call : Service.Bound e (P.learningContext text project k) start w es t (A.contextResult result)) →
    Visible (Bnd.Live.h call (Bnd.round call)) es
      (Q.request text k (just project) nothing (AP.Environment.embeddingsEnabled e))
      (Context.Output.beliefs result) (Context.Output.semanticSearch result)
  context {es = es} {result = result} call = expose
    {f = Bnd.Live.h call (Bnd.round call)} {es = es}
    {bs = Context.Output.beliefs result} {status = Context.Output.semanticSearch result} (Bnd.observed call)
```
