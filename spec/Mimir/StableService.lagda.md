# Can a healthy service actually keep serving requests?

Consider any fixed database with attested coverage and reviewed sources.
Allow an arbitrary sequence of query batches, allocations and idle samples.
Construct the transition checks for the whole sequence. In particular, there
is no need for the user to erase the review history, drain the database or
turn off the provider for the obligations to hold. A warm restart that
does not change durable data needs the same preservation check.

This construction isolates the store and scheduler from ranking and
measurement. It takes read programs and allocator instructions as inputs. The results,
health, resource measurements and the eight laws follow from those inputs.
It does not manufacture observations, benchmark labels or a provider.

```agda
{-# OPTIONS --safe #-}
module Mimir.StableService where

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

open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Mimir.IndexAudit as I
import Mimir.CommitAudit as C
import Mimir.ServiceMeter as M
import Mimir.ServiceQueue as Jobs
import Mimir.SearchDelivery as D
import Mimir.ReleaseEvidence as Release

import Mimir.Journal as Journal
import Mimir.LiveStore as Store
import Mimir.Execution as Flow
import Mimir.ReadProgram as Read
import Mimir.Workload as Test
import Mimir.Allowance as Budget

copy : ∀ {X : Set} {erase : X → Set} {same : X → X → Set} {add : X → Set} →
  (∀ x → same x x) → ∀ xs → Journal.Rows.Edit erase same add xs xs
copy reflexive [] = Journal.Rows.stop
copy reflexive (x ∷ xs) = Journal.Rows.put (reflexive x) (copy reflexive xs)

node : ∀ x → Journal.Copy x x
node (G.beliefNode b) = Journal.claim (refl , refl , refl , refl , refl)
node (G.patternNode x) = Journal.procedure (refl , refl , refl , refl , refl)

module Online {p : Standard} {order : Read.Order} (s : Snapshot) (idsReady : List UUID)
  (scan : I.Scan s (pool (Snp.store s) nothing) idsReady [])
  (reviewed : ∀ x → x ∈ C.sources (Snp.store s) → Reviewed (Snp.store s) x)
  (readings : ℕ → List (Read.Read p order s true))
  (allocations : ℕ → Budget.Sample p) where

  ticks : ℕ → Flow.Tick p order
  ticks n = record
    { snapshot = s ; online = true ; encoderAvailable = true ; judgeAvailable = true
    ; inventory = record { good = idsReady ; bad = [] ; pass = scan
                         ; acknowledgements = [] ; read = Store.end }
    ; readings = readings n ; allocation = allocations n
    ; deletions = [] ; replacements = [] ; unlinks = [] ; withdrawals = []
    ; reviewQueue = [] ; repairQueue = [] }

  module Machine = Flow.Machine ticks
  open Machine using (h)

  queues : ∀ n → Machine.Inbox n
  queues n = record
    { sources = Journal.each _ (λ x m → inj₁ (inj₁ (reviewed x m))) ; holes = [] }

  module Stream = Machine.Stream queues
  program : ∀ n → Stream.Schedule.Round n
  program n = record
    { journal = record
      { nodes = copy node _ ; sources = copy (λ _ → refl) _
      ; origins = copy (λ _ → refl) _ ; grounds = copy (λ _ → refl) _
      ; links = copy (λ _ → refl) _ ; reviews = λ i → copy (λ _ → refl) _ }
    ; rows = record { update = λ b m prior c current same model → Store.install (I.clean scan c current) }
    ; review = Machine.Sched.Reviews.vacant [] ; repair = Machine.Sched.Repairs.vacant [] }

  module Service = Stream.Run program

  correct : Test.Fixed.Profile p order → ApplicationCorrectness p h
  correct = Service.correct

  live : Recurring h Frame.embeddingAvailable
  live n = n , ≤-refl , refl , refl

  answered : ∀ n q → q ∈ readings n → Read.Read.run q ∈ Frame.searches (h n)
  answered n q member = ∈-map⁺ Read.Read.run member
    where open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
```
