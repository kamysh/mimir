# From an accepted belief to a later search

An execution is a sequence of database rounds. Each round contains the
current data, pending queues, actual reads and allocator state. The only
ways to move to a successor are journal instructions and queue turns.
Generate the public observations from the instructions. In particular
a caller cannot choose what was scored, how much was spent, what color
the health indicator showed or when a waiting job will be picked.

For example, recording a lesson, unrelated writes from another agent,
then a paraphrased query may span many rounds. The later proof carries
the actual inference receipt through that interval even if the belief's
confidence changes. It works in a populated database, regardless of which
other beliefs have been repaired. A later retirement, replacement or
encoder change has its own semantics.

```agda
{-# OPTIONS --safe #-}
module Mimir.Execution where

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
import Mimir.ReviewPreparationPublication as P
import Mimir.LearningCandidates as LC
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Mimir.ReadProgram as Read
import Mimir.LiveStore as Store
import Mimir.Journal as Journal
import Mimir.Allowance as Budget
import Mimir.SearchDelivery as D
import Mimir.CommitAudit as C
import Mimir.ReleaseEvidence as Release
import Mimir.Workload as Test
import Mimir.ServiceMeter as Meter
open import Relation.Binary.PropositionalEquality using (cong₂; subst₂)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.Nat using (_≤′_; ≤′-step; ≤′-refl)
open import Data.Nat.Properties using (≤⇒≤′; ≤′⇒≤)
module Body = Read.Read

record Tick (p : Standard) (order : Read.Order) : Set where
  field
    snapshot : Snapshot
    online judgeAvailable encoderAvailable : Bool
    inventory : Store.Inventory snapshot
    readings : List (Read.Read p order snapshot encoderAvailable)
    allocation : Budget.Sample p
    deletions replacements : List UUID
    unlinks : List E.Edge
    withdrawals : List S.Ground
    reviewQueue : List (Maybe L.SourceVersion)
    repairQueue : List (Maybe (Belief × Model))

  observe : Frame
  observe = record
    { snapshot = snapshot ; running = online ; reviewAvailable = judgeAvailable
    ; embeddingAvailable = encoderAvailable ; searches = map Body.run readings
    ; health = I.lamp online encoderAvailable (Store.Inventory.bad inventory)
    ; accepted = Store.Inventory.acknowledgements inventory
    ; quiescent = Budget.Sample.idle allocation ; rssBytes = Budget.Sample.rss allocation
    ; peakBytes = Budget.Sample.peak allocation ; removed = deletions ; replaced = replacements
    ; unlinked = unlinks ; withdrawn = withdrawals }

  issue : ∀ (rs : List (Read.Read p order snapshot encoderAvailable)) → All (D.Delivery p observe) (map Body.run rs)
  issue [] = []
  issue (q ∷ qs) = Body.deliver q observe refl refl ∷ issue qs

module Machine {p : Standard} {order : Read.Order} (ticks : ℕ → Tick p order) where
  h : History
  h n = Tick.observe (ticks n)
  module Sched = Store.Run h
  module Grade = Test.Fixed p order

  record Inbox (n : ℕ) : Set where
    field
      sources : All (λ s → Resolved h s n ⊎ just s ∈ Tick.reviewQueue (ticks n)) (C.sources (db h n))
      holes : All (λ b → just (b , Snp.encoder (at h n)) ∈ Tick.repairQueue (ticks n))
        (Store.Inventory.bad (Tick.inventory (ticks n)))

  state : ∀ n → Inbox n → Sched.State n
  state n pending = record
    { stock = Tick.inventory (ticks n) ; reviews = Tick.reviewQueue (ticks n)
    ; repairs = Tick.repairQueue (ticks n) ; reviewList = Inbox.sources pending
    ; repairList = Inbox.holes pending ; reads = refl ; lamp = refl }

  module Stream (pending : ∀ n → Inbox n) where
    module Schedule = Sched.Next (λ n → state n (pending n))
    module Run (program : ∀ n → Schedule.Round n) where
      module Storage = Schedule.Proof program

      observations : Release.OperationLog p h
      observations = record
        { patrol = Storage.patrol ; compareBacklogs = Storage.continuity
        ; commits = Storage.delta ; intake = Storage.intake
        ; queries = λ n → Tick.issue (ticks n) (Tick.readings (ticks n))
        ; allocations = λ n → Budget.Sample.memory (Tick.allocation (ticks n)) (h n) refl refl refl }

      module Proof = Release.Proof observations
      module Log = Release.OperationLog observations

      -- This applies to every insert, including direct writes and ordinary
      -- learning publications. No benchmark, availability or query premise.
      newlyIndexed : ∀ n b → b ∈ S.beliefs (db h (suc n)) →
        (∀ old → old ∈ S.beliefs (db h n) → B.identity old ≢ B.identity b) →
        Indexed (at h (suc n)) b
      newlyIndexed n = Journal.Write.Run.newIndexed (h n) (at h (suc n))
        (Schedule.Round.journal (program n))

      searchable : Discoverability h
      searchable = C.discover h Storage.patrol Storage.continuity

      -- The sequence records the version read at every commit. A new
      -- confidence is harmless. Reusing a UUID for a different text is not.
      survives : ∀ n last (belief : ℕ → Belief) →
        (∀ i → n ≤ i → i ≤ last → belief i ∈ pool (db h i) nothing) →
        (∀ i → n ≤ i → suc i ≤ last → SameClaim (belief i) (belief (suc i)) ×
          Snp.encoder (at h i) ≡ Snp.encoder (at h (suc i))) →
        Indexed (at h n) (belief n) → ∀ k → n ≤′ k → k ≤ last → Indexed (at h k) (belief k)
      survives n last bs present stable first .n ≤′-refl _ = first
      survives n last bs present stable first (suc k) (≤′-step le) bound =
        Discoverability.retains searchable k (bs k) (bs (suc k)) (present k (≤′⇒≤ le) prior)
          (survives n last bs present stable first k le prior) (present (suc k) (≤′⇒≤ (≤′-step le)) bound)
          (proj₁ (stable k (≤′⇒≤ le) bound)) (proj₂ (stable k (≤′⇒≤ le) bound))
        where prior = ≤-trans (Data.Nat.Properties.m≤n⇒m≤1+n (≤-refl {x = k})) bound

      insertToScore : ∀ n (bs : ℕ → Belief) →
        bs (suc n) ∈ S.beliefs (db h (suc n)) →
        (∀ old → old ∈ S.beliefs (db h n) → B.identity old ≢ B.identity (bs (suc n))) →
        ∀ k → suc n ≤ k →
        (∀ i → suc n ≤ i → i ≤ k → bs i ∈ pool (db h i) nothing) →
        (∀ i → suc n ≤ i → suc i ≤ k → SameClaim (bs i) (bs (suc i)) ×
          Snp.encoder (at h i) ≡ Snp.encoder (at h (suc i))) →
        ∀ a → a ∈ Frame.searches (h k) →
        ValidQuery (at h k) a → bs k ∈ candidates (at h k) a → B.identity (bs k) ∈ Search.scored a
      insertToScore n bs new fresh k le present stable a ran query scoped =
        D.Delivery.includes (Log.query k a ran) query (bs k) scoped
          (survives (suc n) k bs present stable (newlyIndexed n _ new fresh) k (≤⇒≤′ le) ≤-refl)
```

## Does learning make a difference to the next reader?

A review can reuse an existing identity. Follow the declared text and
memory through its registry entry even in that case. The reader needs
a working encoder, an enabled nonblank request and the belief in scope.
Those conditions force participation even if some other row is broken.
Participation in scoring does not promise the belief wins a top-k slot.

```agda
      module Safety = Release.Safety observations

      learned : ∀ n i v → v ∈ J.World.histories (ledger (db h (suc n))) i →
        ¬ (v ∈ J.World.histories (ledger (db h n)) i) →
        ∀ key text memory origin → LC.belief key text memory origin ∈
          V.Review.candidates (J.Version.requested v) →
        Σ Belief λ b → b ∈ S.beliefs (db h (suc n)) × B.content b ≡ text ×
          B.memory b ≡ memory × Indexed (at h (suc n)) b
      learned n i v written fresh key text memory origin member
        with Acquisition.publishes (C.acquire h Storage.intake) n i v written fresh
          (LC.belief key text memory origin) member
      ... | registration , registered , source , declared , active , b , present , id , content , kind , row =
        b , present , content , kind , row

      toScore : ∀ n (bs : ℕ → Belief) → Indexed (at h n) (bs n) →
        ∀ k → n ≤ k →
        (∀ i → n ≤ i → i ≤ k → bs i ∈ pool (db h i) nothing) →
        (∀ i → n ≤ i → suc i ≤ k → SameClaim (bs i) (bs (suc i)) ×
          Snp.encoder (at h i) ≡ Snp.encoder (at h (suc i))) →
        ∀ a → a ∈ Frame.searches (h k) → Frame.embeddingAvailable (h k) ≡ true →
        Read.requestOn (Search.request a) → bs k ∈ candidates (at h k) a →
        B.identity (bs k) ∈ Search.scored a
      toScore n bs first k le present stable a ran up (on , named) scoped =
        D.Delivery.includes (Log.query k a ran)
          (D.Delivery.provider (Log.query k a ran) up on named (D.nonempty scoped)) (bs k) scoped
          (survives n k bs present stable first k (≤⇒≤′ le) ≤-refl)

      prediction : ∀ (fixture : Grade.Inputs) c → c ∈ Standard.corpus p →
        ∀ n a → Matches h c n a →
        Search.returned a ≡ Grade.prediction (Case.snapshot c) (Case.request c)
      prediction fixture c selected n a (same , req , m , live)
        with ∈-map⁻ Body.run {xs = Tick.readings (ticks n)} m
      ... | q , present , eq = trans (cong Search.returned eq)
        (Grade.exact q c same (trans (sym (cong Search.request eq)) req) live
          (Grade.Inputs.ready fixture c selected))

      rejected : Grade.Inputs → Grade.Failed (Standard.corpus p) → ¬ Evaluation p h
      rejected fixture (c , chosen , fails) (ok , exercised , idle) with exercised c chosen
      ... | n , a , ran = fails (subst (Grade.Credit c) (prediction fixture c chosen n a ran)
        (proj₂ (Effectiveness.quality (ApplicationCorrectness.effectiveness ok) c chosen n a ran)))

      effective : Grade.Profile → Effectiveness p h
      Effectiveness.mechanics (effective plan) n a m = D.Delivery.mechanics (Log.query n a m)
      Effectiveness.service (effective plan) n a m = D.Delivery.serve (Log.query n a m)
      Effectiveness.quality (effective plan) c chosen n a ran =
        Proof.benchmark c (Grade.Inputs.ready fixture c chosen) n a ran ,
        subst (Grade.Credit c) (sym (prediction fixture c chosen n a ran))
          (C.get (Grade.Profile.grades plan) chosen)
        where fixture = Grade.Profile.fixture plan

      correct : Grade.Profile → ApplicationCorrectness p h
      correct plan = record
        { preservation = C.preserves h Storage.delta ; discoverability = searchable
        ; acquisition = C.acquire h Storage.intake ; effectiveness = effective plan
        ; recovery = I.restoration h Storage.patrol ; honesty = Proof.honest
        ; performance = Proof.timely ; resources = Meter.memoryLaw p h Log.allocations }
```
