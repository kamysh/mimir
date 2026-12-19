# What happens when work exceeds the allowance?

Reserve a slice before starting an effect. The continuation sees only the
remainder. An attempt that would not fit has no issue instruction. The
caller must choose a cheaper plan or take an explicit failure path, still
paying for the response. In particular, retry cannot start a fresh account.
The four dimensions stay separate so spare milliseconds cannot purchase
another full table read. A stop returns unused capacity.

Reservations describe actions the application may take. Actual elapsed
time and transferred bytes are environment observations. An external
timeout must include cancellation and delivery. If a host cannot enforce
a slice, the corresponding run cannot be certified on that host.

```agda
{-# OPTIONS --safe #-}
module Mimir.Allowance where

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
import Mimir.ServiceMeter as M
module C = Cost
open import Data.Nat.Properties using (+-mono-≤)

_⊕_ : Cost → Cost → Cost
a ⊕ b = record
  { elapsedMs = C.elapsedMs a + C.elapsedMs b
  ; roundTrips = C.roundTrips a + C.roundTrips b
  ; bytesRead = C.bytesRead a + C.bytesRead b
  ; rowsDecoded = C.rowsDecoded a + C.rowsDecoded b }

data Stage : Set where
  admission snapshotRead embed refresh score expand retry respond : Stage

data Plan : Cost → Set where
  stop : ∀ {remaining} → Plan remaining
  issue : ∀ {remaining} → Stage → (slice used : Cost) →
    C.elapsedMs used ≤ C.elapsedMs slice → C.roundTrips used ≤ C.roundTrips slice →
    C.bytesRead used ≤ C.bytesRead slice → C.rowsDecoded used ≤ C.rowsDecoded slice →
    Plan remaining → Plan (slice ⊕ remaining)

events : ∀ {b} → Plan b → List Cost
events stop = []
events (issue action slice used _ _ _ _ rest) = used ∷ events rest

charge : ∀ {b} → Plan b → Cost
charge plan = record
  { elapsedMs = M.total (map C.elapsedMs (events plan))
  ; roundTrips = M.total (map C.roundTrips (events plan))
  ; bytesRead = M.total (map C.bytesRead (events plan))
  ; rowsDecoded = M.total (map C.rowsDecoded (events plan)) }

record Paid {b : Cost} (plan : Plan b) : Set where
  field
    timePaid : M.Reserve (C.elapsedMs b) (map C.elapsedMs (events plan))
    callsPaid : M.Reserve (C.roundTrips b) (map C.roundTrips (events plan))
    bytesPaid : M.Reserve (C.bytesRead b) (map C.bytesRead (events plan))
    rowsPaid : M.Reserve (C.rowsDecoded b) (map C.rowsDecoded (events plan))

paid : ∀ {b} (plan : Plan b) → Paid plan
paid stop = record { timePaid = M.unused ; callsPaid = M.unused
  ; bytesPaid = M.unused ; rowsPaid = M.unused }
paid (issue {rest} a slice used t c b r tail) = record
  { timePaid = M.debit {cap = C.elapsedMs slice} {rest = C.elapsedMs rest} t ≤-refl (Paid.timePaid (paid tail))
  ; callsPaid = M.debit {cap = C.roundTrips slice} {rest = C.roundTrips rest} c ≤-refl (Paid.callsPaid (paid tail))
  ; bytesPaid = M.debit {cap = C.bytesRead slice} {rest = C.bytesRead rest} b ≤-refl (Paid.bytesPaid (paid tail))
  ; rowsPaid = M.debit {cap = C.rowsDecoded slice} {rest = C.rowsDecoded rest} r ≤-refl (Paid.rowsPaid (paid tail)) }

meter : ∀ {b} (plan : Plan b) → M.Meter b (charge plan)
meter plan = record { charges = events plan ; time = Paid.timePaid (paid plan)
  ; calls = Paid.callsPaid (paid plan) ; bytes = Paid.bytesPaid (paid plan)
  ; rows = Paid.rowsPaid (paid plan) ; exact = refl }
```

## Resident allocations

Every resident allocation of the parent or an owned worker consumes a
disjoint part of a common capacity. At idle the allocator must return
enough memory to fit the smaller pool. The observer includes every change,
including temporary allocations freed before the endpoint. Merely reading
RSS after a worker exits would miss those allocations.

```agda
data Heap : ℕ → Set where
  free : ∀ {n} → Heap n
  allocate : ∀ {left} bytes → Heap left → Heap (bytes + left)

sizes : ∀ {n} → Heap n → List ℕ
sizes free = []
sizes (allocate bytes rest) = bytes ∷ sizes rest

fits : ∀ {n m} (heap : Heap n) → n ≤ m → M.Reserve m (sizes heap)
fits free le = M.unused
fits (allocate {left} bytes rest) le =
  M.debit {cap = bytes} {rest = left} ≤-refl le (fits rest ≤-refl)

samples : ∀ {n} (heaps : List (Heap n)) → M.Interval n (map sizes heaps)
samples [] = M.quiet
samples (heap ∷ rest) = M.sample (fits heap ≤-refl) (samples rest)

limit : Standard → Bool → ℕ
limit p true = Standard.idleBytes p
limit p false = Standard.peakBytes p

upper : ∀ p quiet → limit p quiet ≤ Standard.peakBytes p
upper p true = Standard.ordered p
upper p false = ≤-refl

settled : ∀ p quiet → quiet ≡ true → limit p quiet ≤ Standard.idleBytes p
settled p .true refl = ≤-refl

record Sample (p : Standard) : Set where
  field
    idle : Bool
    current : Heap (limit p idle)
    earlier : List (Heap (Standard.peakBytes p))

  rss = M.total (sizes current)
  peak = M.high rss (map sizes earlier)

  memory : ∀ f → Frame.quiescent f ≡ idle → Frame.rssBytes f ≡ rss →
    Frame.peakBytes f ≡ peak → M.Memory p f
  memory f quiet bytes maximum = record
    { resident = sizes current ; earlier = map sizes earlier
    ; current = fits current (upper p idle)
    ; settled = λ eq → fits current (settled p idle (trans (sym quiet) eq))
    ; samples = samples earlier ; rss = bytes ; peak = maximum }
```
