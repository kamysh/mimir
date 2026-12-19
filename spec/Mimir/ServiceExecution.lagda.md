# Which executions count as Mimir?

A single operation can be locally legal while the service fails its
purpose. Combine the request protocol with durable commit checks, scheduled
service and externally observed costs. A frame ends at the next committed
change. Reads linearize at their final snapshot. Two concurrent reads can
use successive frames with equal stored values. A caller's preflight and
provider costs remain charged to that caller.

The execution includes an initial historical database. It
does not require an initial vector for every belief. It requires the first
partition and the first queue positions. A restart, a migration and a
failed request confer no authority to erase knowledge. At a change of
encoder, take a new receipt snapshot and recompute the backlog.

## Connecting the public answer to the read

Use the same event list as the guarded application execution. Both search
and learning context can submit a vector read. Citation collection replaces
the envelope around a belief and must preserve its identity. An error before
an answer still needs cost reservations. It is never a benchmark success.

A query receipt for the right text is insufficient if the database
actually scored a different vector. Read the vector from the same event
that produced the scored identifiers and compare it with the receipt.
For cost, bracket the event list with admission and delivery. Include one
external observation for each effect, including a failed attempt before
a retry. The measurement covers all work until the next boundary. This
makes dropping a measurement or resetting the allowance during a retry
ill-typed. The host supplies the physical values of the counters.

```agda
{-# OPTIONS --safe #-}
module Mimir.ServiceExecution where

open import Mimir.Purpose
import Mimir.SearchProjection as Compact
import Mimir.SharedEncoder as Shared
import Mimir.SearchBudget as Budget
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

open import Data.Integer using (+_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Mimir.ApplicationProtocol as AP
import Mimir.ApplicationBehavior as AB
import Mimir.PublicRequest as P
import Mimir.ProjectDeletion as Project
import Mimir.EvidenceRead as Evidence
import Mimir.LearningContextProtocol as Context
import Mimir.ReviewObservation as O
import Mimir.ReleaseEvidence as Release
import Mimir.SearchDelivery as D
import Mimir.Allowance as Budget
import Mimir.ServiceMeter as Meter
import Mimir.Execution as Flow
import Mimir.ReadProgram as Read
import Mimir.Workload as Test
import Mimir.McpEnvelope as Envelope
import Mimir.StructuredValue as JSON
import Mimir.CommitAudit as C
import Mimir.IndexAudit as I
import Mimir.Reembedding as Repair

tag : Q.SemanticStatus → Status
tag Q.performed = complete
tag Q.partialIndex = degraded
tag Q.noEligibleBeliefs = empty
tag (Q.notAvailable _) = unavailable

NoRelease : Frame → Set
NoRelease f = Frame.removed f ≡ [] × Frame.replaced f ≡ [] ×
  Frame.withdrawn f ≡ [] × Frame.unlinked f ≡ []

module Call (e : AP.Environment) where
  module A = AP.Run e using (Event; searchEffect; retrieval; contextEffect; Result;
    relevantResult; groundedResult; contextResult; learned; snapshot; module Learn; State; start; startRequest; GuardedRuns)
  module Env = AP.Environment

  scores : List A.Event → List UUID
  scores [] = []
  scores ((A.searchEffect (A.retrieval (Q.vectorQuery _ _ bs _ _)) , inj₂ is) ∷ rest) =
    Q.scopedScores bs is
  scores ((A.contextEffect (Context.retrieving _ (Q.vectorQuery _ _ bs _ _)) , inj₂ is) ∷ rest) =
    Q.scopedScores bs is
  scores (_ ∷ rest) = scores rest

  vector : List A.Event → Maybe S.Vector
  vector [] = nothing
  vector ((A.searchEffect (A.retrieval (Q.vectorQuery _ _ _ _ v)) , inj₂ _) ∷ rest) = just v
  vector ((A.contextEffect (Context.retrieving _ (Q.vectorQuery _ _ _ _ v)) , inj₂ _) ∷ rest) = just v
  vector (_ ∷ rest) = vector rest

  output : Maybe Receipt → Maybe S.Vector
  output nothing = nothing
  output (just item) = just (Receipt.output item)

  data Spans : List A.Event → List Cost → Set where
    finish : ∀ delivery → Spans [] (delivery ∷ [])
    effect : ∀ event cost {es cs} → Spans es cs → Spans (event ∷ es) (cost ∷ cs)

  counted : ∀ {es cs} → Spans es cs → length cs ≡ suc (length es)
  counted (finish delivery) = refl
  counted (effect event cost rest) = cong suc (counted rest)

  record Measured (p : Standard) (events : List A.Event) (f : Frame) : Set where
    field
      plan : Budget.Plan (Standard.budget p)
      admission : Cost
      charges : List Cost
      observed : Spans events charges
      charged : Budget.events plan ≡ admission ∷ charges
      attached : All (λ a → Search.cost a ≡ Budget.charge plan) (Frame.searches f)

    completeBill : length (Budget.events plan) ≡ suc (suc (length events))
    completeBill = trans (cong length charged) (cong suc (counted observed))

    bounded : Within (Budget.charge plan) (Standard.budget p)
    bounded = Meter.account (Budget.meter plan)

  Accounting : Standard → Frame → P.Request → List A.Event → Set
  Accounting p f (P.relevant _ _ _ _ _ _) events = Measured p events f
  Accounting p f (P.learningContext _ _ _) events = Measured p events f
  Accounting _ _ _ _ = ⊤

  Answer : Frame → List A.Event → Q.Request → List Belief → Q.SemanticStatus → Set
  Answer f events r bs status = Σ Search λ a →
    Frame.searches f ≡ a ∷ [] × Search.request a ≡ r × Search.scored a ≡ scores events ×
    output (Search.queryReceipt a) ≡ vector events ×
    Search.returned a ≡ ids bs × Search.status a ≡ tag status

  Acknowledged : Frame → O.Snapshot → Set
  Acknowledged f row = Σ L.SourceVersion λ s → s ∈ Frame.accepted f ×
    SV.payload s ≡ O.Snapshot.experience row × (+ SV.revision s) ≡ O.Snapshot.revision row

  Report : Standard → Frame → Frame → P.Request → List A.Event → A.Result → Set
  Report p f g (P.relevant text k scope pref _ _) events (A.relevantResult result) =
    Answer f events (Q.request text k scope pref (Env.embeddingsEnabled e))
      (Q.Report.beliefs result) (Q.Report.semanticSearch result)
  Report p f g (P.relevant text k scope pref _ _) events (A.groundedResult (inj₂ result)) =
    Answer f events (Q.request text k scope pref (Env.embeddingsEnabled e))
      (map Evidence.Grounded.belief (Q.Report.beliefs result)) (Q.Report.semanticSearch result)
  Report p f g (P.learningContext text project k) events (A.contextResult result) =
    Answer f events (Q.request text k (just project) nothing (Env.embeddingsEnabled e))
      (Context.Output.beliefs result) (Context.Output.semanticSearch result)
  Report p f g (P.relevant _ _ _ _ _ _) events _ =
    Frame.searches f ≡ []
  Report p f g (P.learningContext _ _ _) events _ =
    Frame.searches f ≡ []
  Report p f g _ events (A.learned _ (A.Learn.transacted (A.Learn.T.applied row))) =
    Frame.searches f ≡ [] × Acknowledged g row
  Report p f g _ events (A.learned _ (A.Learn.transacted (A.Learn.T.replayed row _))) =
    Frame.searches f ≡ [] × Acknowledged g row
  Report p f g _ events _ = Frame.searches f ≡ []

  Authority : AB.Purpose → Frame → Set
  Authority (AB.change AB.removeClaim) f = Frame.replaced f ≡ []
  Authority (AB.change AB.removeProcedure) f = Frame.replaced f ≡ []
  Authority (AB.change AB.forgetProject) f = Frame.replaced f ≡ []
  Authority (AB.change AB.retire) f = Frame.replaced f ≡ []
  Authority (AB.change AB.unlinkEvidence) f =
    Frame.removed f ≡ [] × Frame.replaced f ≡ [] × Frame.unlinked f ≡ []
  Authority (AB.change AB.clearIndex) f =
    Frame.removed f ≡ [] × Frame.replaced f ≡ [] × Frame.unlinked f ≡ []
  Authority (AB.change AB.indexDocument) f =
    Frame.removed f ≡ [] × Frame.replaced f ≡ [] × Frame.unlinked f ≡ []
  Authority (AB.change AB.publishJudgment) f = Frame.removed f ≡ [] × Frame.replaced f ≡ []
  Authority (AB.change AB.recordObservation) f = Frame.removed f ≡ [] × Frame.replaced f ≡ []
  Authority _ f = NoRelease f

  -- Resolve the grant against the old store. Project membership after
  -- deletion would provide no evidence that the deleted item was owned.
  Targets : P.Request → Frame → Set
  Targets (P.delete kind id) f = All (λ i → i ≡ id) (Frame.removed f)
  Targets (P.removeEvidence b chunk) f = All
    (λ g → S.Ground.belief g ≡ b × S.Ground.chunk g ≡ chunk) (Frame.withdrawn f)
  Targets (P.deleteProject project) f = All
    (λ i → i ∈ Project.ownedExperiences project (W.learning w) ⊎
      Σ G.Node (λ x → x ∈ S.nodes w × G.nodeID x ≡ i × G.nodeProject x ≡ just project))
    (Frame.removed f)
    where w = Snp.store (Frame.snapshot f)
  Targets _ f = ⊤

  data Entry (request : P.Request) : A.State → Set where
    localCall : Entry request (A.start request)
    tool : ∀ id name raw → Entry request (A.startRequest id name raw request)

  record Request (p : Standard) (f g : Frame) : Set where
    field
      request : P.Request
      events : List A.Event
      result : A.Result
      active : Frame.running f ≡ true
      standard : Env.unicode e ≡ Standard.unicode p
      snapshot : Frame.snapshot f ≡ A.snapshot (Snp.store (Frame.snapshot f))
      written : Frame.snapshot g ≡ A.snapshot (Snp.store (Frame.snapshot g))
      targets : Targets request f
      authority : Authority (AB.purpose request) f
      initial : A.State
      entryPoint : Entry request initial
      effects : AB.Frame (Snp.store (Frame.snapshot f)) (AB.purpose request) (Snp.store (Frame.snapshot g))
      route : A.GuardedRuns initial (Snp.store (Frame.snapshot f)) events
        (Snp.store (Frame.snapshot g)) result
      billing : Accounting p f request events
      observation : Report p f g request events result
```

## Who checks maintenance and failed calls?

Every transition consumes one frame. A restart or wait leaves durable data
alone. An upgrade can change representation, with no releases, and must
pass the same delta and backlog rules. A background repair publishes only
the selected batch and uses the same source check and post-write scan
as a requested rebuild. A failed attempt is a wait if no data committed.
A lost acknowledgement after a commit uses the actual committed transition.
This prevents using a restart to hide the intermediate state.

The recorded authority is the independently authorized subset of the
request's effects. The category check above further restricts which kinds
of release each operation can use. For example, a query or repair may
never carry a deletion, and an unlink cannot release a belief. An observer
must never generate permissions by inspecting a diff after the fact.

```agda
data Action (p : Standard) (f g : Frame) : Set where
  publicCall : ∀ e → Call.Request e p f g → Action p f g
  pause : NoRelease f → Frame.searches f ≡ [] →
    Snp.store (Frame.snapshot f) ≡ Snp.store (Frame.snapshot g) → Action p f g
  upgrade : NoRelease f → Frame.searches f ≡ [] →
    Frame.running f ≡ false → Snp.store (Frame.snapshot f) ≡ Snp.store (Frame.snapshot g) → Action p f g
  restore : ∀ is (batch : Repair.PreparedVectors is) →
    NoRelease f → Frame.searches f ≡ [] → Frame.running f ≡ true →
    Frame.embeddingAvailable f ≡ true →
    Repair.Restoration is (Frame.snapshot f) (Frame.snapshot g) →
    Repair.SourcesMatch batch (Snp.store (Frame.snapshot f)) →
    Snp.store (Frame.snapshot g) ≡ Repair.publish batch (Snp.store (Frame.snapshot f)) →
    Action p f g

```

## What makes an action an execution?

Fix the release profile before the first request. Each action shares its
two snapshots with the journal and both queue turns. A guarded reply
alone cannot complete a call. For example, a review that stored its
declaration without materializing its belief cannot supply the journal
instruction for that commit. A read that claims full coverage on a broken
index cannot agree with the generated search in the same frame.

A correction can remove one review while a different review still
supersedes the same belief. Commit the edits to both lists together.
The next reader must see exactly the identities it would get by
replaying all active reviews. This law applies to every project,
including the unscoped query. A read-only frame may keep both lists.

Release evaluation adds the local encoder trial to the existing replay.
The request for every frozen case and the idle observation must fall
inside the measured window of this same history. For example, if the
fourth required query takes four seconds, stopping the clock after
three quick queries would hide that delay. A small synthetic run can
demonstrate a legal operation but cannot qualify the populated workload
for release.
The reference encoder and physical observations come from the test
environment. The latency decision depends on the recorded calls.

```agda
record ServiceExecution (p : Standard) (order : Read.Order) : Set where
  field
    profile : Test.Fixed.Profile p order
    ticks : ℕ → Flow.Tick p order
  module Machine = Flow.Machine ticks
  open Machine using (h) public
  field
    queues : ∀ n → Machine.Inbox n
    projection : ∀ n → Compact.Transaction (db h n) (db h (suc n))

  scopeAtCommit : ∀ n scope → Compact.Transaction.visible (projection n) scope ≡
    map Compact.thin (pool (db h (suc n)) scope)
  scopeAtCommit n scope = Compact.updated (db h n) (db h (suc n))
    (Compact.Transaction.reviews (projection n)) (Compact.Transaction.claims (projection n)) scope
  module Stream = Machine.Stream queues
  field
    steps : ∀ n → Action p (h n) (h (suc n)) × Stream.Schedule.Round n
  module Run = Stream.Run (λ n → proj₂ (steps n))
  correct : ApplicationCorrectness p h
  correct = Run.correct profile

  evaluated : ∀ {ref end} {trace : Shared.Local ref h} →
    (replay : Release.Replay p h) → Budget.Trial ref h trace end →
    (∀ c (selected : c ∈ Standard.corpus p) →
      proj₁ (C.get (Release.Replay.requests replay) selected) < end) →
    Release.Replay.idleAt replay < end →
    Evaluation p h × Budget.Window.Speed trace end
  evaluated replay trial casesInWindow idleInWindow =
    (correct , (λ c selected → C.get (Release.Replay.requests replay) selected) ,
     Release.Replay.idleAt replay , Release.Replay.running replay , Release.Replay.settled replay) ,
    Budget.Trial.latency trial

-- Identify one particular public action, including the envelope state,
-- its two durable worlds and every effect. Replaying a different request
-- on the same database cannot serve as a witness.
record Bound (e : AP.Environment) (request : P.Request) (start : AP.Run.State e)
  (before : S.World) (events : List (AP.Run.Event e)) (after : S.World)
  (reply : AP.Run.Result e) : Set where
  field
    standard : Standard
    order : Read.Order
    service : ServiceExecution standard order
    round : ℕ
  module Live = ServiceExecution service
  field
    call : Call.Request e standard (Live.h round) (Live.h (suc round))
    executed : proj₁ (Live.steps round) ≡ publicCall e call
    selected : Call.Request.request call ≡ request
    entered : Call.Request.initial call ≡ start
    previous : db Live.h round ≡ before
    trace : Call.Request.events call ≡ events
    committed : db Live.h (suc round) ≡ after
    answer : Call.Request.result call ≡ reply

  requirements : ApplicationCorrectness standard Live.h
  requirements = Live.correct

  module Protocol = Call e
  observed : Protocol.Report standard (Live.h round) (Live.h (suc round)) request events reply
  observed = subst (Protocol.Report standard (Live.h round) (Live.h (suc round)) request events) answer
    (subst (λ es → Protocol.Report standard (Live.h round) (Live.h (suc round)) request es
       (Protocol.Request.result call)) trace
       (subst (λ q → Protocol.Report standard (Live.h round) (Live.h (suc round)) q
         (Protocol.Request.events call) (Protocol.Request.result call)) selected
         (Protocol.Request.observation call)))

  measured : Protocol.Accounting standard (Live.h round) request events
  measured = subst (Protocol.Accounting standard (Live.h round) request) trace
    (subst (λ q → Protocol.Accounting standard (Live.h round) q (Protocol.Request.events call))
      selected (Protocol.Request.billing call))

  -- Even if other rows need repair, a live query scores this owner.
  participated : ∀ r bs status → Protocol.Answer (Live.h round) events r bs status →
    Frame.embeddingAvailable (Live.h round) ≡ true → Read.requestOn r →
    ∀ b → b ∈ Read.rows (at Live.h round) r → Indexed (at Live.h round) b →
    B.identity b ∈ Protocol.scores events
  participated r bs status (a , singleton , same , scoresEq , rest) up enabled b eligible row =
    subst (B.identity b ∈_) scoresEq (D.Delivery.includes delivery
      (D.Delivery.provider delivery up (proj₁ on) (proj₂ on) (D.nonempty inScope)) b inScope row)
    where
    member : a ∈ Frame.searches (Live.h round)
    member = subst (a ∈_) (sym singleton) (here refl)
    delivery = Live.Run.Log.query round a member
    on = subst Read.requestOn (sym same) enabled
    inScope = subst (λ q → b ∈ Read.rows (at Live.h round) q) (sym same) eligible
```

## Does the public status actually agree with the scan?

The protocol checks every identity in the pool against the scored list.
The maintenance view checks whether the backlog is empty. These decisions
must agree even when the database returns tied distances in a different
order. The only identity premise is that an owner identifies a single
belief in this snapshot. Without it, a score for one text could mask
a missing row for a different text with the same owner. On an empty
pool retrieval bypasses the vector phase altogether.

```agda
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Relation.Nullary using (yes; no)

SingleOwner : List Belief → Set
SingleOwner bs = ∀ b c → b ∈ bs → c ∈ bs → B.identity b ≡ B.identity c → b ≡ c

agreement : ∀ {s bs good bad scored} → bs ≢ [] → SingleOwner bs →
  I.Scan s bs good bad → good Perm.↭ scored →
  tag (Q.coverage bs scored) ≡ D.badge bs scored bad
agreement {bs = []} ne one audit order = ⊥-elim (ne refl)
agreement {bs = _ ∷ _} {scored = []} ne one audit order = refl
agreement {bs = bs@(_ ∷ _)} {bad = []} {scored = scored@(_ ∷ _)} ne one audit order
  with Q.checkScores bs scored
... | yes _ = refl
... | no omitted = ⊥-elim (omitted λ b m →
  ∈-resp-↭ order (I.include audit m (I.clean audit b m)))
agreement {s} {bs@(_ ∷ _)} {bad = b ∷ bad} {scored = scored@(_ ∷ _)} ne one audit order
  with Q.checkScores bs scored
... | no _ = refl
... | yes all with I.reason audit (here refl)
...   | found , broken with I.sound audit (∈-resp-↭ (Perm.↭-sym order) (all b found))
...     | c , present , id , ok =
  ⊥-elim (broken (subst (Indexed s) (one c b present found id) ok))
```
