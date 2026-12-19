# What does a service trace establish?

The execution machine derives these intermediate facts from its steps.
Workload computes grades independently of the log. A replay records
which requests actually ran, including the required paraphrase.

```agda
{-# OPTIONS --safe #-}
module Mimir.ReleaseEvidence where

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

open import Data.Nat.Properties using (*-mono-≤; m≤n⇒m≤1+n)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Mimir.SearchDelivery as D
import Mimir.ServiceMeter as M
import Mimir.IndexAudit as I
import Mimir.CommitAudit as Commit
open import Mimir.CommitAudit using (get)
module A = Search
module Req = Q.Request

hasPool : ∀ c → pool (Snp.store (Case.snapshot c)) (Req.project (Case.request c)) ≢ []
hasPool c = find (Case.expected c) refl (Case.relevant c)
  where
  find : ∀ xs → Case.expected c ≡ xs → 0 < length xs →
    pool (Snp.store (Case.snapshot c)) (Req.project (Case.request c)) ≢ []
  find [] eq ()
  find (i ∷ is) eq pos with Case.visible c i (subst (i ∈_) (sym eq) (here refl))
  ... | found = λ none → D.nonempty found (cong ids none)

record OperationLog (p : Standard) (h : History) : Set where
  field
    patrol : ∀ n → I.Patrol h n
    compareBacklogs : ∀ n → Commit.Continuity h n (patrol n) (patrol (suc n))
    commits : ∀ n → Commit.Delta (h n) (at h (suc n))
    intake : ∀ n → Commit.Intake h n
    queries : ∀ n → All (D.Delivery p (h n)) (Frame.searches (h n))
    allocations : ∀ n → M.Memory p (h n)

  query : ∀ n a → a ∈ Frame.searches (h n) → D.Delivery p (h n) a
  query n a m = get (queries n) m

```

## Composing the eight guarantees

The proof is pointwise in the complete log. It uses the local queue rules
to derive progress over infinite executions. All the other checks are made
at the observed commit or final read snapshot. Only the quality clause
needs independent labels. In particular, a failed benchmark cannot excuse
a missing acknowledgement, misleading status or excess allocation.

```agda
module Proof {p : Standard} {h : History} (log : OperationLog p h) where
  open OperationLog log
  module Send = D.Delivery

  honest : Honest h
  Honest.ready honest n = I.Patrol.ready (patrol n)
  Honest.alarm honest n = I.Patrol.alarm (patrol n)
  Honest.success honest n a m = Send.success (query n a m)
  Honest.delivered honest n a m = Send.delivered (query n a m)
  Honest.vacant honest n a m = Send.vacant (query n a m)
  Honest.noRows honest n a m = Send.noRows (query n a m)
  Honest.partial honest n a m = Send.partial (query n a m)
  Honest.offline honest n a m poolSome none = inj₁ (Send.offline (query n a m) poolSome none)

  timely : Performance p h
  timely n a m = M.account (Send.meter (query n a m))

  benchmark : ∀ c → Covered (Case.snapshot c) (Req.project (Case.request c)) → ∀ n a → Matches h c n a → A.status a ≡ complete
  benchmark c t n a (same , request , m , up) = Send.serve (query n a m) up
    (trans (cong Req.embeddingsEnabled request) (Case.semantic c))
    (trans (cong (λ r → Mimir.Text.nonblank (Req.query r)) request) (Case.named c))
    (λ none → hasPool c (trans (sym (cong₂ (λ s r → pool (Snp.store s) (Req.project r))
      same request)) none))
    (subst₂ (λ s r → Covered s (Req.project r)) (sym same) (sym request) t)
    where
    open import Relation.Binary.PropositionalEquality using (cong₂; subst₂)
    import Mimir.Text

```

## Has the benchmark actually run?

Use the independent driver's log. Each scheduled case needs an observed
request, the frozen snapshot and a successful service opportunity. An
unexecuted case cannot disappear by returning no results. In particular
the paraphrase required by the standard produces an actual complete
search with enough credited identities. A separate live idle sample
prevents evaluating idle cost on a permanently stopped process.

```agda
record Replay (p : Standard) (h : History) : Set where
  field
    requests : All (λ c → Σ ℕ λ n → Σ Search (Matches h c n)) (Standard.corpus p)
    idleAt : ℕ
    running : Frame.running (h idleAt) ≡ true
    settled : Frame.quiescent (h idleAt) ≡ true

paraphraseServed : ∀ {p h} → Evaluation p h →
  Σ Case λ c → c ∈ Standard.corpus p × NoWords (Standard.unicode p) c ×
    (Σ ℕ λ n → Σ Search λ a → Matches h c n a × A.status a ≡ complete × Recall p c a)
paraphraseServed {p} (ok , exercised , idle) with Standard.paraphrase p
... | c , chosen , novel with exercised c chosen
...   | n , a , ran = c , chosen , novel , n , a , ran ,
  Effectiveness.quality (ApplicationCorrectness.effectiveness ok) c chosen n a ran
```

## Can an ungraded installation hide a missing vector?

Even when nobody has selected a relevance benchmark, running with an
eligible unindexed belief implies an impaired lamp. A complete answer
requires a receipt for every eligible candidate in that request. If an
eligible statement remains stable and service opportunities recur, every
suffix that starts with a hole has a later indexed witness. These laws
apply before calibration. A bad model cannot invalidate a repair obligation.

```agda
module Safety {p : Standard} {h : History} (log : OperationLog p h) where
  open OperationLog log

  warning : ∀ n b → Frame.running (h n) ≡ true →
    b ∈ pool (db h n) nothing → ¬ Indexed (at h n) b → Frame.health (h n) ≡ impaired
  warning n b up present gap = I.Patrol.alarm (patrol n) up (λ all → gap (all b present))

  neverSilent : ∀ n a → a ∈ Frame.searches (h n) → ∀ b →
    b ∈ candidates (at h n) a → ¬ Indexed (at h n) b → A.status a ≢ complete
  neverSilent n a m b eligible gap reported =
    gap (proj₁ (proj₂ (proj₂ (D.Delivery.success (query n a m) reported)) b eligible))

  cannotStall : Recurring h Frame.embeddingAvailable → ∀ n b →
    b ∈ pool (db h n) nothing → ¬ Indexed (at h n) b →
    (∀ k → n ≤ k → Current h b k × Snp.encoder (at h k) ≡ Snp.encoder (at h n)) →
    (∀ k → n ≤ k → ¬ Restored h b k) → ⊥
  cannotStall live n b present gap fixed missing
    with I.restoration h patrol live n b present gap fixed
  ... | k , later , witness = missing k later witness
```
