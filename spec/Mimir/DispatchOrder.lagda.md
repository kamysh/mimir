# Why can't a new arrival jump ahead of a pending repair?

Queue positions used to be certificates supplied alongside an execution.
Here the only updates are append and remove the head followed by append.
Availability comes from the environment before dispatch. Without an
opportunity, preserve the prefix across shutdown or restart. With one, a
nonempty queue must consume its head. Finishing early is also allowed.
One transaction may finish several jobs. Already settled work may leave
the queue on a subsequent round using its dated settlement.

A queue may reserve finite slots for other work. For example, a read
can coincide with an available encoder while a repair waits behind a
reserved slot. Only appending slots is legal. A new slot cannot delay
a job already in line. This lets two queues share a serial writer.

The proof tracks a particular occurrence. A second copy of the same job
at the tail cannot replace its earlier position. Appending preserves its
distance from the head. Serving the head consumes one position, including
the last one when the job itself is served.

```agda
{-# OPTIONS --safe #-}
module Mimir.DispatchOrder where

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
open import Data.List using (_++_)
open import Data.Nat using (_≤′_; ≤′-refl; ≤′-step; _≤?_)
open import Data.Nat.Properties using (≤⇒≤′; ≤′⇒≤; m≤n⇒m≤1+n; n≮n)
open import Relation.Nullary using (yes; no)

data At {X : Set} (x : X) : ℕ → List X → Set where
  first : ∀ {xs} → At x 1 (x ∷ xs)
  later : ∀ {i y xs} → At x i xs → At x (suc i) (y ∷ xs)

locate : ∀ {X : Set} {x : X} {xs} → x ∈ xs → Σ ℕ (λ i → At x i xs)
locate (here refl) = _ , first
locate (there m) with locate m
... | i , pos = suc i , later pos

append : ∀ {X : Set} {x : X} {i xs} (ys : List X) → At x i xs → At x i (xs ++ ys)
append ys first = first
append ys (later pos) = later (append ys pos)

uniquePath : ∀ {a b} (p q : a ≤′ b) → p ≡ q
uniquePath ≤′-refl ≤′-refl = refl
uniquePath ≤′-refl (≤′-step q) = ⊥-elim (n≮n _ (≤′⇒≤ q))
uniquePath (≤′-step p) ≤′-refl = ⊥-elim (n≮n _ (≤′⇒≤ p))
uniquePath (≤′-step p) (≤′-step q) rewrite uniquePath p q = refl

module Line {X : Set} (h : History) (available : Frame → Bool) (done : X → ℕ → Set) where
  Live : ℕ → Set
  Live k = Frame.running (h k) ≡ true × available (h k) ≡ true

  data Turn (n : ℕ) : List (Maybe X) → List (Maybe X) → Set where
    vacant : ∀ news → Turn n [] news
    hold : ∀ {xs} news → ¬ Live n → Turn n xs (xs ++ news)
    yieldSlot : ∀ {xs} news → Turn n (nothing ∷ xs) (xs ++ news)
    serve : ∀ {x xs} news → done x n ⊎ done x (suc n) → Turn n (just x ∷ xs) (xs ++ news)

  module Trace (line : ℕ → List (Maybe X)) (turn : ∀ n → Turn n (line n) (line (suc n)))
               (x : X) (start : ℕ) (queued : just x ∈ line start) where
    module D = Jobs.Dispatch h available (done x)
    data Track (n : ℕ) (xs : List (Maybe X)) : Set where
      ended : D.Closed start n → Track n xs
      waiting : ∀ {i} → At (just x) i xs → Track n xs

    distance : ∀ {n xs} → Track n xs → ℕ
    distance (ended _) = zero
    distance (waiting {i} _) = i

    advance : ∀ {n xs ys} → start ≤ n → Turn n xs ys → Track n xs → Track (suc n) ys
    advance le step (ended (k , old , now , d)) = ended (k , old , m≤n⇒m≤1+n now , d)
    advance le (hold news off) (waiting pos) = waiting (append news pos)
    advance le (yieldSlot news) (waiting (later pos)) = waiting (append news pos)
    advance {n} le (serve news (inj₁ d)) (waiting first) =
      ended (n , le , m≤n⇒m≤1+n ≤-refl , d)
    advance {n} le (serve news (inj₂ d)) (waiting first) =
      ended (suc n , m≤n⇒m≤1+n le , ≤-refl , d)
    advance le (serve news d) (waiting (later pos)) = waiting (append news pos)

    cost : ∀ {n xs ys} (le : start ≤ n) (step : Turn n xs ys) (t : Track n xs) →
      D.Closed start n ⊎ (distance (advance le step t) ≤ distance t ×
        (Live n → suc (distance (advance le step t)) ≤ distance t))
    cost le step (ended d) = inj₁ d
    cost le (hold news off) (waiting pos) = inj₂ (≤-refl , λ live → ⊥-elim (off live))
    cost le (yieldSlot news) (waiting (later pos)) = inj₂ (m≤n⇒m≤1+n ≤-refl , λ _ → ≤-refl)
    cost le (serve news (inj₁ d)) (waiting first) = inj₂ (z≤n , λ _ → ≤-refl)
    cost le (serve news (inj₂ d)) (waiting first) = inj₂ (z≤n , λ _ → ≤-refl)
    cost le (serve news (inj₁ d)) (waiting (later pos)) = inj₂ (m≤n⇒m≤1+n ≤-refl , λ _ → ≤-refl)
    cost le (serve news (inj₂ d)) (waiting (later pos)) = inj₂ (m≤n⇒m≤1+n ≤-refl , λ _ → ≤-refl)

    track : ∀ {n} → start ≤′ n → Track n (line n)
    track ≤′-refl = waiting (proj₂ (locate queued))
    track (≤′-step p) = advance (≤′⇒≤ p) (turn _) (track p)

    position : ℕ → ℕ
    position n with start ≤? n
    ... | yes le = distance (track (≤⇒≤′ le))
    ... | no _ = 0

    exact : ∀ {n} (p : start ≤′ n) → position n ≡ distance (track p)
    exact {n} p with start ≤? n
    ... | no off = ⊥-elim (off (≤′⇒≤ p))
    ... | yes le rewrite uniquePath (≤⇒≤′ le) p = refl

    ticket : D.Ticket start
    D.Ticket.position ticket = position
    D.Ticket.step ticket n le rewrite exact (≤⇒≤′ le) | exact (≤′-step (≤⇒≤′ le)) =
      cost (≤′⇒≤ (≤⇒≤′ le)) (turn n) (track (≤⇒≤′ le))
```
