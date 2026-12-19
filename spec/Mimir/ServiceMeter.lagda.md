# Who pays for a retry?

Give one request a finite allowance when it enters Mimir. Each step reserves
part of the remaining allowance before it runs. Charge the observed work,
including waiting for the provider and delivering an error. For example,
with two reads reserved and one already spent, a retry needing two more
reads cannot start. Giving each attempt its own fresh allowance would hide
arbitrary retry cost. The observer partitions elapsed time into disjoint
intervals and attributes all database activity to the initiating request.
Parallel work shares elapsed time and contributes all its bytes and rows.

The dependency contract is explicit. Each actual charge must fit its
reservation, including timeout handling. To promise a concrete budget one
must show the plan fits and instrument **every** path. These proofs say
nothing about network speed by themselves.

```agda
{-# OPTIONS --safe #-}
module Mimir.ServiceMeter where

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

open import Data.Nat using (_⊔_)
open import Data.Nat.Properties using (+-mono-≤; ⊔-lub; m≤m⊔n)

data Reserve : ℕ → List ℕ → Set where
  unused : ∀ {n} → Reserve n []
  debit : ∀ {n x cap rest xs} → x ≤ cap → cap + rest ≤ n →
    Reserve rest xs → Reserve n (x ∷ xs)

total : List ℕ → ℕ
total [] = 0
total (x ∷ xs) = x + total xs

bounded : ∀ {n xs} → Reserve n xs → total xs ≤ n
bounded unused = z≤n
bounded (debit cost limit next) = ≤-trans (+-mono-≤ cost (bounded next)) limit

module C = Cost

record Meter (budget observed : Cost) : Set where
  field
    charges : List Cost
    time : Reserve (C.elapsedMs budget) (map C.elapsedMs charges)
    calls : Reserve (C.roundTrips budget) (map C.roundTrips charges)
    bytes : Reserve (C.bytesRead budget) (map C.bytesRead charges)
    rows : Reserve (C.rowsDecoded budget) (map C.rowsDecoded charges)
    exact : observed ≡ record
      { elapsedMs = total (map C.elapsedMs charges)
      ; roundTrips = total (map C.roundTrips charges)
      ; bytesRead = total (map C.bytesRead charges)
      ; rowsDecoded = total (map C.rowsDecoded charges) }

account : ∀ {b c} → Meter b c → Within c b
account m rewrite Meter.exact m =
  bounded (Meter.time m) , bounded (Meter.calls m) ,
  bounded (Meter.bytes m) , bounded (Meter.rows m)
```

## Concurrent ownership

Reserve memory for the parent and all its workers together. At each change
of ownership or residency, take the sum of the live charges. Include the
endpoint even if nothing changed. The high-water mark is the maximum over
the interval. At an externally determined idle boundary even retained
buffers need idle reservations. A worker exit alone cannot clear them.
The outside observer supplies exhaustive charges in bytes with shared pages
accounted for consistently.

```agda
high : ℕ → List (List ℕ) → ℕ
high now [] = now
high now (xs ∷ rest) = high now rest ⊔ total xs

data Interval (cap : ℕ) : List (List ℕ) → Set where
  quiet : Interval cap []
  sample : ∀ {xs rest} → Reserve cap xs → Interval cap rest → Interval cap (xs ∷ rest)

envelope : ∀ {now cap samples} → now ≤ cap → Interval cap samples →
  now ≤ high now samples × high now samples ≤ cap
envelope le quiet = ≤-refl , le
envelope le (sample allocation rest) with envelope le rest
... | lower , upper = ≤-trans lower (m≤m⊔n _ _) , ⊔-lub upper (bounded allocation)

record Memory (p : Standard) (f : Frame) : Set where
  field
    resident : List ℕ
    earlier : List (List ℕ)
    current : Reserve (Standard.peakBytes p) resident
    settled : Frame.quiescent f ≡ true → Reserve (Standard.idleBytes p) resident
    samples : Interval (Standard.peakBytes p) earlier
    rss : Frame.rssBytes f ≡ total resident
    peak : Frame.peakBytes f ≡ high (total resident) earlier

memoryLaw : ∀ p h → (∀ n → Memory p (h n)) → Resources p h
Resources.idle (memoryLaw p h observed) n idle rewrite Memory.rss (observed n) =
  bounded (Memory.settled (observed n) idle)
Resources.peak (memoryLaw p h observed) n
  rewrite Memory.rss (observed n) | Memory.peak (observed n) =
    envelope (bounded (Memory.current (observed n))) (Memory.samples (observed n))
```
