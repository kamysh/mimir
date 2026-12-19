# What belongs in the repair queue?

Start from the eligible beliefs at the read snapshot. Walk them once, retaining
a receipt for every good row and a reason for every rejected row. The same
partition drives scoring, health and repair. An owner-only anti-join misses
a same-size vector produced by a previous encoder. A count can also hide
one missing owner behind another owner's duplicate. Here each input must
take exactly one branch. Conflicting values, missing provenance, zero norm,
stale text and wrong dimension all prevent acceptance.

```agda
{-# OPTIONS --safe #-}
module Mimir.IndexAudit where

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

import Mimir.ServiceQueue as Jobs

data Scan (s : Snapshot) : List Belief → List UUID → List Belief → Set where
  end : Scan s [] [] []
  use : ∀ {b bs good bad} → Indexed s b → Scan s bs good bad →
    Scan s (b ∷ bs) (B.identity b ∷ good) bad
  fix : ∀ {b bs good bad} → ¬ Indexed s b → Scan s bs good bad →
    Scan s (b ∷ bs) good (b ∷ bad)

-- The check is supplied by the receipt verifier. Either answer requires
-- evidence about the very same snapshot. It cannot skip an owner.
partition : ∀ s → (∀ b → Indexed s b ⊎ ¬ Indexed s b) →
  ∀ bs → Σ (List UUID) λ good → Σ (List Belief) (Scan s bs good)
partition s check [] = [] , [] , end
partition s check (b ∷ bs) with partition s check bs | check b
... | good , bad , rest | inj₁ ok = _ , _ , use ok rest
... | good , bad , rest | inj₂ gap = _ , _ , fix gap rest

module _ {s : Snapshot} where
  include : ∀ {bs good bad b} → Scan s bs good bad → b ∈ bs → Indexed s b → B.identity b ∈ good
  include (use row rest) (here refl) ok = here refl
  include (use row rest) (there later) ok = there (include rest later ok)
  include (fix gap rest) (here refl) ok = ⊥-elim (gap ok)
  include (fix gap rest) (there later) ok = include rest later ok

  sound : ∀ {bs good bad i} → Scan s bs good bad → i ∈ good →
    Σ Belief λ b → b ∈ bs × B.identity b ≡ i × Indexed s b
  sound (use row rest) (here refl) = _ , here refl , refl , row
  sound (use row rest) (there later) with sound rest later
  ... | b , member , proof = b , there member , proof
  sound (fix gap rest) found with sound rest found
  ... | b , member , proof = b , there member , proof

  enqueue : ∀ {bs good bad b} → Scan s bs good bad → b ∈ bs → ¬ Indexed s b → b ∈ bad
  enqueue (use row rest) (here refl) gap = ⊥-elim (gap row)
  enqueue (use row rest) (there later) gap = enqueue rest later gap
  enqueue (fix missing rest) (here refl) gap = here refl
  enqueue (fix missing rest) (there later) gap = there (enqueue rest later gap)

  reason : ∀ {bs good bad b} → Scan s bs good bad → b ∈ bad → b ∈ bs × ¬ Indexed s b
  reason (fix missing rest) (here refl) = here refl , missing
  reason (fix missing rest) (there later) with reason rest later
  ... | member , gap = there member , gap
  reason (use row rest) found with reason rest found
  ... | member , gap = there member , gap

  clean : ∀ {bs good} → Scan s bs good [] → ∀ b → b ∈ bs → Indexed s b
  clean (use row rest) b (here refl) = row
  clean (use row rest) b (there later) = clean rest b later
```

## When is service ready?

The operator sees an unverified installation while stopped, an impaired
one when service is unavailable or backlog exists and a healthy one only
after a clean scan. This is a logical view of each commit. Keeping the
partition incrementally is possible provided it has exactly the same
evidence. Scanning the database on every query is unnecessary.

```agda
lamp : Bool → Bool → List Belief → Health
lamp false _ _ = unverified
lamp true false _ = impaired
lamp true true [] = healthy
lamp true true (_ ∷ _) = impaired

green : ∀ running available bad → lamp running available bad ≡ healthy →
  running ≡ true × available ≡ true × bad ≡ []
green true true [] refl = refl , refl , refl
green true true (_ ∷ _) ()

record Patrol (h : History) (n : ℕ) : Set where
  field
    readyIDs : List UUID
    backlog : List Belief
    inspected : Scan (at h n) (pool (db h n) nothing) readyIDs backlog
    indicator : Frame.health (h n) ≡ lamp (Frame.running (h n))
      (Frame.embeddingAvailable (h n)) backlog
    waiting : ∀ b → b ∈ backlog → Jobs.RepairSlot h b n

  ready : Frame.health (h n) ≡ healthy →
    Frame.running (h n) ≡ true × Frame.embeddingAvailable (h n) ≡ true × Covered (at h n) nothing
  ready eq with green _ _ backlog (trans (sym indicator) eq)
  ... | up , service , none = up , service , clean (subst (Scan _ _ readyIDs) none inspected)

  alarm : Frame.running (h n) ≡ true → ¬ Covered (at h n) nothing → Frame.health (h n) ≡ impaired
  alarm up gap = trans indicator (warning _ _ backlog up inspected gap)
    where
    warning : ∀ r e bad → r ≡ true → Scan (at h n) (pool (db h n) nothing) readyIDs bad →
      ¬ Covered (at h n) nothing → lamp r e bad ≡ impaired
    warning .true e [] refl rows broken = ⊥-elim (broken (clean rows))
    warning .true true (_ ∷ _) refl rows broken = refl
    warning .true false (_ ∷ _) refl rows broken = refl

restoration : ∀ h → (∀ n → Patrol h n) → Recovery h
restoration h observe = Jobs.recover h λ n b present broken →
  Patrol.waiting (observe n) b (enqueue (Patrol.inspected (observe n)) present broken)
```
