# When may we claim that search is fast enough?

Freeze the hardware, concurrency, database, idle timeout, model and
request sequence before collecting a release trace. Start with a populated
database with at least 16,088 visible beliefs, the size of the reference replay,
and include a cold load, warm global and project searches, more
than one client, a maintenance interval and a settled idle observation.
For example, one cold call followed by twenty global and twenty project
queries must contribute all 41 timings. Reporting only successful fast
queries or only PostgreSQL time would reward a broken service. Include
queue delay, retry, inference, both database snapshots and delivery.
Fault injection has a separate run. A failed or incomplete answer in
the healthy speed trial fails the trial.

For each warm scope the median limit is 350 ms global and 250 ms scoped.
Use nearest rank, the first value at which at least half the observations
have arrived. The 95th percentile limit is 500 ms in each scope. For
twenty requests, nineteen must finish by that deadline. Requiring both
scopes prevents a popular fast scope from hiding a slow one. Every cold
call must finish in 1,500 ms. A fixed prefix of the history is selected
by the external workload, never by the candidate. The prefix includes
the initial frame. All times are integer milliseconds rounded up.

```agda
{-# OPTIONS --safe #-}
module Mimir.SearchBudget where

open import Mimir.Purpose
import Mimir.SharedEncoder as E
import Mimir.ServiceMeter as M
import Mimir.RetrievalProtocol as Q
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; _≤ᵇ_)
open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (just; nothing)
open import Data.List using (List; []; _∷_; _++_; length; map; filterᵇ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (_×_; _,_; Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; subst)

data Group : Set where
  cold global project : Group

pick : Group → Bool → Search → Bool
pick cold false a = true
pick cold true a = false
pick global false a = false
pick project false a = false
pick global true a with Q.Request.project (Search.request a)
... | just _ = false
... | nothing = true
pick project true a with Q.Request.project (Search.request a)
... | just _ = true
... | nothing = false

elapsed : Search → ℕ
elapsed a = Cost.elapsedMs (Search.cost a)

within : ℕ → List ℕ → ℕ
within ms times = length (filterᵇ (λ t → t ≤ᵇ ms) times)

Warm : ℕ → List ℕ → Set
Warm target ts = 0 < length ts × length ts ≤ 2 * within target ts ×
  95 * length ts ≤ 100 * within 500 ts

open import Relation.Nullary using (Dec; yes; no)
open import Data.Nat using (_≤?_)

both : ∀ {A B : Set} → Dec A → Dec B → Dec (A × B)
both (yes x) (yes y) = yes (x , y)
both (no reject) _ = no λ { (x , _) → reject x }
both _ (no reject) = no λ { (_ , y) → reject y }

warm? : ∀ target ts → Dec (Warm target ts)
warm? target ts = both (1 ≤? length ts)
  (both (length ts ≤? 2 * within target ts) (95 * length ts ≤? 100 * within 500 ts))

cold? : ∀ ts → Dec (All (_≤ 1500) ts)
cold? [] = yes []
cold? (x ∷ xs) with x ≤? 1500 | cold? xs
... | yes ok | yes more = yes (ok ∷ more)
... | no late | _ = no λ { (ok ∷ _) → late ok }
... | _ | no late = no λ { (_ ∷ more) → late more }

module Window {ref h} (trace : E.Local ref h) where
  times : Group → ℕ → List ℕ
  times group zero = []
  times group (suc n) = times group n ++ map elapsed
    (filterᵇ (pick group (E.warm (E.Local.admission trace n))) (Frame.searches (h n)))

  accounted : ∀ group n →
    length (times group (suc n)) ≡ length (times group n) +
      length (filterᵇ (pick group (E.warm (E.Local.admission trace n))) (Frame.searches (h n)))
  accounted group n = count (times group n)
    (filterᵇ (pick group (E.warm (E.Local.admission trace n))) (Frame.searches (h n)))
    where
    count : ∀ xs ys → length (xs ++ map elapsed ys) ≡ length xs + length ys
    count [] [] = refl
    count [] (y ∷ ys) = cong suc (count [] ys)
    count (x ∷ xs) ys = cong suc (count xs ys)

  Speed : ℕ → Set
  Speed n = Warm 350 (times global n) × Warm 250 (times project n) ×
    0 < length (times cold n) × All (_≤ 1500) (times cold n)

  decide : ∀ n → Dec (Speed n)
  decide n = both (warm? 350 (times global n))
    (both (warm? 250 (times project n))
      (both (1 ≤? length (times cold n)) (cold? (times cold n))))
```

## Who owns the memory?

Measure all processes concurrently. Count the shared encoder exactly
once, including any loader and transient copies. Separate high-water
marks added together would invent overlap. A single idle sample could
instead miss the loading peak. Capture the initial state and each
residency change. The observer supplies the byte counts and roles.
The sum and peak must agree with the application history. PostgreSQL
runs separately. A mapped file still counts while resident.

During loading allow 550 MiB for the encoder. Once running allow
500 MiB. After expiry allow 10 MiB for the unloaded service and
25 MiB per idle MCP client. A stopped client cannot stand in for an
idle client. Include simultaneous sessions, an actual load and a
running inference. A helper that retains a graph belongs to the
encoder even when named differently.

```agda
data Phase : Set where
  absent loading active : Phase

MiB : ℕ → ℕ
MiB n = n * 1048576

ceiling : Phase → ℕ
ceiling absent = MiB 10
ceiling loading = MiB 550
ceiling active = MiB 500

record Sample : Set where
  field
    phase : Phase
    encoderBytes : ℕ
    clients other : List ℕ
  sizes : List ℕ
  sizes = encoderBytes ∷ (clients ++ other)

fits : Sample → Set
fits s = Sample.encoderBytes s ≤ ceiling (Sample.phase s)

record Interval (f : Frame) : Set where
  field
    final : Sample
    earlier : List Sample
    sum : Frame.rssBytes f ≡ M.total (Sample.sizes final)
    peak : Frame.peakBytes f ≡ M.high (Frame.rssBytes f) (map Sample.sizes earlier)
    charges : All fits (final ∷ earlier)
    idle : Frame.quiescent f ≡ true → All (λ b → b ≤ MiB 25) (Sample.clients final)
  samples : List Sample
  samples = final ∷ earlier

resident : E.Slot → Phase
resident E.unloaded = absent
resident (E.loaded _) = active

record Trial (ref : E.Reference) (h : History) (trace : E.Local ref h) (end : ℕ) : Set where
  field
    latency : Window.Speed trace end
    success : ∀ n → n < end → All (λ a → Search.status a ≡ complete) (Frame.searches (h n))
    accounting : ∀ n → Interval (h n)
    residency : ∀ n → Sample.phase (Interval.final (accounting n)) ≡
      resident (E.Local.slot trace (suc n))
    startup : ∀ n → E.warm (E.Local.admission trace n) ≡ false →
      E.warm (E.Local.slot trace (suc n)) ≡ true →
      loading ∈ map Sample.phase (Interval.earlier (accounting n))
    populated : ∀ n → n < end → 16088 ≤ length (pool (db h n) nothing)
    indexed : ∀ n → n < end → Covered (at h n) nothing
    concurrent : Σ ℕ λ n → n < end × 2 ≤ length (Sample.clients (Interval.final (accounting n)))
    settled : Σ ℕ λ n → n < end × Frame.running (h n) ≡ true × Frame.quiescent (h n) ≡ true ×
      Sample.phase (Interval.final (accounting n)) ≡ absent ×
      0 < length (Sample.clients (Interval.final (accounting n)))
    exercised : ∀ phase → Σ ℕ λ n → n < end ×
      phase ∈ map Sample.phase (Interval.samples (accounting n))
```
