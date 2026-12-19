# How does a storage round become observable?

The scan walks the durable pool. A read acknowledgement selects an
occurrence from the stored source list. Index maintenance either carries
the old receipt and its row or installs a replacement with fresh evidence.
A missing old receipt cannot be carried. At startup the scan includes
historical rows, even if no request arrived for them.

```agda
{-# OPTIONS --safe #-}
module Mimir.LiveStore where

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
import Mimir.SearchProjection as Project
import Mimir.ServiceQueue as Jobs
import Mimir.CandidateRegistry as Registry
import Mimir.ReviewPreparationPublication as P
import Mimir.LearningCandidates as LC
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Mimir.DispatchOrder as FIFO
import Mimir.Journal as Journal
import Mimir.CommitAudit as C

data Select {X : Set} (xs : List X) : List X → Set where
  end : Select xs []
  pick : ∀ {x ys} → x ∈ xs → Select xs ys → Select xs (x ∷ ys)

selected : ∀ {X : Set} {xs ys : List X} → Select xs ys → All (λ x → x ∈ xs) ys
selected end = []
selected (pick m rest) = m ∷ selected rest

record Inventory (s : Snapshot) : Set where
  field
    good : List UUID
    bad : List Belief
    pass : I.Scan s (pool (Snp.store s) nothing) good bad
    acknowledgements : List L.SourceVersion
    read : Select (C.sources (Snp.store s)) acknowledgements

-- Only the owner, input and model determine whether a receipt can be
-- carried. Score changes do not invalidate it.
data WriteRow (s t : Snapshot) (b c : Belief) (old : Indexed s b) : Set where
  keep : Indexed.evidence old ∈ Snp.receipts t →
    (B.identity c , Receipt.output (Indexed.evidence old)) ∈ W.beliefVectors (Snp.store t) →
    (∀ v → (B.identity c , v) ∈ W.beliefVectors (Snp.store t) →
      v ≡ Receipt.output (Indexed.evidence old)) → WriteRow s t b c old
  install : Indexed t c → WriteRow s t b c old

carry : ∀ {s t b c old} → WriteRow s t b c old → SameClaim b c →
  Snp.encoder s ≡ Snp.encoder t → Indexed t c
carry (install fresh) same model = fresh
carry {s} {t} {b} {c} {old} (keep present row only) (identity , text , _) model =
  Project.Unchanged.carry {proof = old} {t = t} {c = c} record
    { ownerEq = identity ; text = text ; encoder = model ; retained = present
    ; forward = λ v found → subst (λ x → (B.identity c , x) ∈ W.beliefVectors (Snp.store t))
        (sym (Indexed.unique old v found)) row
    ; backward = λ v found → subst (λ x → (B.identity b , x) ∈ W.beliefVectors (Snp.store s))
        (sym (only v found)) (Indexed.stored old) }

record Revision (s t : Snapshot) : Set where
  field
    update : ∀ b → b ∈ pool (Snp.store s) nothing → (row : Indexed s b) →
      ∀ c → c ∈ pool (Snp.store t) nothing → SameClaim b c →
      Snp.encoder s ≡ Snp.encoder t → WriteRow s t b c row
```

## Which jobs can leave?

A review leaves on publication, supersession or withdrawal. A repair
leaves on restoration or an actual change of claim or encoder. The
queue key includes the original encoder. An unresolved item must be
enqueued, including a row found during restart. Queue turns operate on
adjacent observations only. Neither queue receives an eventuality proof.

```agda
module Run (h : History) where
  Key = Belief × Model

  retiredJob : Key → ℕ → Set
  retiredJob (b , model) k = Restored h b k ⊎ ¬ (Current h b k × Snp.encoder (at h k) ≡ model)

  module Reviews = FIFO.Line h Frame.reviewAvailable (Resolved h)
  module Repairs = FIFO.Line h Frame.embeddingAvailable retiredJob

  record State (n : ℕ) : Set where
    field
      stock : Inventory (at h n)
      reviews : List (Maybe L.SourceVersion)
      repairs : List (Maybe Key)
      reviewList : All (λ s → Resolved h s n ⊎ just s ∈ reviews) (C.sources (db h n))
      repairList : All (λ b → just (b , Snp.encoder (at h n)) ∈ repairs) (Inventory.bad stock)
      reads : Frame.accepted (h n) ≡ Inventory.acknowledgements stock
      lamp : Frame.health (h n) ≡ I.lamp (Frame.running (h n))
        (Frame.embeddingAvailable (h n)) (Inventory.bad stock)

  module Next (states : ∀ n → State n) where
    reviewLine = λ n → State.reviews (states n)
    repairLine = λ n → State.repairs (states n)

    record Round (n : ℕ) : Set where
      field
        journal : Journal.Write.Program (h n) (at h (suc n))
        rows : Revision (at h n) (at h (suc n))
        review : Reviews.Turn n (reviewLine n) (reviewLine (suc n))
        repair : Repairs.Turn n (repairLine n) (repairLine (suc n))

    module Proof (rounds : ∀ n → Round n) where
      reviewStep = λ n → Round.review (rounds n)
      repairStep = λ n → Round.repair (rounds n)

      ticket : ∀ n s → s ∈ C.sources (db h n) → Jobs.ReviewSlot h s n
      ticket n s m with C.get (State.reviewList (states n)) m
      ... | inj₁ done = record { position = λ _ → zero ; step = λ k le →
        inj₁ (n , ≤-refl , le , done) }
      ... | inj₂ queued = Reviews.Trace.ticket reviewLine reviewStep s n queued

      intake : ∀ n → C.Intake h n
      intake n = record
        { acknowledgements = subst (All (λ s → s ∈ C.sources (db h n)))
          (sym (State.reads (states n))) (selected (Inventory.read (State.stock (states n))))
        ; outstanding = Journal.each _ (ticket n)
        ; ledgerCheck = λ i → Journal.each _ λ v m →
          inserted i v m }
        where
        module Jn = Journal.Write (h n) (at h (suc n))
        inserted : ∀ i v → v ∈ C.versions (db h (suc n)) i →
          v ∈ C.versions (db h n) i ⊎ C.Batch (at h (suc n)) i v
        inserted i v m with Jn.HistoryOf.inserted i (Jn.Program.reviews (Round.journal (rounds n)) i) m
        ... | inj₁ found = inj₁ found
        ... | inj₂ emitted = inj₂ (Journal.batch emitted)

      patrol : ∀ n → I.Patrol h n
      patrol n = record
        { readyIDs = Inventory.good stock ; backlog = Inventory.bad stock
        ; inspected = Inventory.pass stock ; indicator = State.lamp (states n)
        ; waiting = λ b m → Repairs.Trace.ticket repairLine repairStep
          (b , Snp.encoder (at h n)) n (C.get (State.repairList (states n)) m) }
        where stock = State.stock (states n)

      continuity : ∀ n → C.Continuity h n (patrol n) (patrol (suc n))
      C.Continuity.explain (continuity n) model = Journal.each _ λ c queued b past same →
        let now , missing = I.reason (I.Patrol.inspected (patrol (suc n))) queued
        in I.enqueue (I.Patrol.inspected (patrol n)) past λ old →
          missing (carry (Revision.update (Round.rows (rounds n)) b past old c now same model) same model)

      delta : ∀ n → C.Delta (h n) (at h (suc n))
      delta n = Journal.Write.Run.delta (h n) (at h (suc n)) (Round.journal (rounds n))
```
