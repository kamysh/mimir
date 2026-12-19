# How can an old job survive a restart without starving?

A job's position counts how many successful service rounds can pass before
it must leave the queue. New work joins behind existing jobs. A restart may
reconstruct positions from durable order, but cannot increase them. Moving
the deadline forward after each restart would admit starvation. A round is
an independent opportunity to commit, including authorization and usable
dependencies. An ignored opportunity still counts. An unavailable provider
does not consume a slot. With three jobs ahead, four such rounds suffice.

Each job has a finite initial position. Different jobs may have different
positions and arrivals need never stop. At every observation the dispatcher
must either settle the job or record an outstanding position. A live round
consumes at least one position. The proof first walks to the next external
opportunity and then recurses on the strictly smaller allowance. There is
no hypothesis saying that any job will eventually be chosen.

```agda
{-# OPTIONS --safe #-}
module Mimir.ServiceQueue where

open import Mimir.Purpose
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _+_; _*_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m≤n⇒m≤1+n; ≤-reflexive)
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

module Dispatch (h : History) (available : Frame → Bool) (done : ℕ → Set) where
  Live : ℕ → Set
  Live n = Frame.running (h n) ≡ true × available (h n) ≡ true

  -- A withdrawal may be visible in only one frame. Its dated receipt
  -- discharges later rounds without pretending the source is still there.
  Closed : ℕ → ℕ → Set
  Closed start n = Σ ℕ (λ k → start ≤ k × k ≤ n × done k)

  record Ticket (start : ℕ) : Set where
    field
      position : ℕ → ℕ
      step : ∀ n → start ≤ n → Closed start n ⊎
        (position (suc n) ≤ position n × (Live n → suc (position (suc n)) ≤ position n))

  module Run {start : ℕ} (t : Ticket start) where
    open Ticket t

    -- A job that terminates between two opportunities need not stay terminal.
    open import Data.Nat using (_≤′_; ≤′-refl; ≤′-step)
    open import Data.Nat.Properties using (≤⇒≤′; ≤′⇒≤)

    walk : ∀ {n k} → start ≤ n → n ≤′ k →
      Eventually start done ⊎ position k ≤ position n
    walk begun ≤′-refl = inj₂ ≤-refl
    walk {n} {suc k} begun (≤′-step order) with walk begun order
    ... | inj₁ d = inj₁ d
    ... | inj₂ le with step k (≤-trans begun (≤′⇒≤ order))
    ...   | inj₁ (i , le′ , _ , d) = inj₁ (i , le′ , d)
    ...   | inj₂ (weak , _) = inj₂ (≤-trans weak le)

    finish : Recurring h available → ∀ fuel n → start ≤ n → position n ≤ fuel →
      Eventually start done
    finish live fuel n begun budget with live n
    ... | k , order , opportunity with walk begun (≤⇒≤′ order)
    ...   | inj₁ d = d
    ...   | inj₂ le with step k (≤-trans begun order)
    ...     | inj₁ (i , le′ , _ , d) = i , le′ , d
    ...     | inj₂ (_ , consume) with fuel | ≤-trans (consume opportunity) (≤-trans le budget)
    ...       | zero | ()
    ...       | suc left | s≤s smaller = finish live left (suc k)
                (m≤n⇒m≤1+n (≤-trans begun order)) smaller


    settles : Recurring h available → Eventually start done
    settles live = finish live (position start) start ≤-refl ≤-refl

ReviewSlot : History → L.SourceVersion → ℕ → Set
ReviewSlot h s = Dispatch.Ticket h Frame.reviewAvailable (Resolved h s)

-- A new text, retirement or encoder change cancels this particular job.
-- The scan of the new state issues the replacement independently.
RepairSlot : History → Belief → ℕ → Set
RepairSlot h b n = Dispatch.Ticket h Frame.embeddingAvailable
  (λ k → Restored h b k ⊎ ¬ (Current h b k × Snp.encoder (at h k) ≡ Snp.encoder (at h n))) n

recover : ∀ h → (∀ n b → b ∈ pool (db h n) nothing → ¬ Indexed (at h n) b →
  RepairSlot h b n) → Recovery h
recover h issue live n b present broken stable
  with Dispatch.Run.settles h Frame.embeddingAvailable _ (issue n b present broken) live
... | k , le , inj₁ indexed = k , le , indexed
... | k , le , inj₂ cancelled = ⊥-elim (cancelled (stable k le))
```
