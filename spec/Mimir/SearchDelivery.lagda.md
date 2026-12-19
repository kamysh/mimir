# What did a successful search cover?

The vector database orders the good portion of the receipt scan. Reordering
is allowed, omission and invention are forbidden. A failed or disabled
embedding yields no scored identities. A usable query on an incomplete
collection still scores every usable row. Token matches and graph expansion
can contribute results without increasing the number of scored vectors.

Check the protocol's identity-based decision independently against the
pool, scores and backlog. Derive the size bound from the final ranking cut.
Counting only the database vector rows would miss lexical and graph hits.
For example, ten eligible beliefs, nine scored and one awaiting repair give
a degraded answer, even if the requested limit is one. Zero scored identities
on that pool means unavailable. An empty pool takes precedence.

```agda
{-# OPTIONS --safe #-}
module Mimir.SearchDelivery where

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
import Mimir.ServiceMeter as M
open import Mimir.Text using (nonblank)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Mimir.CommitAudit using (get)
module A = Search
module Req = Q.Request

badge : List Belief → List UUID → List Belief → Status
badge [] _ _ = empty
badge (_ ∷ _) [] _ = unavailable
badge (_ ∷ _) (_ ∷ _) [] = complete
badge (_ ∷ _) (_ ∷ _) (_ ∷ _) = degraded

-- Order is checked separately by the database protocol.
data Attempt (s : Snapshot) (a : Search) (good : List UUID) : Set where
  ranked : ValidQuery s a → good Perm.↭ A.scored a → Attempt s a good
  fallback : ¬ ValidQuery s a → A.scored a ≡ [] → Attempt s a good

module _ {s : Snapshot} {a : Search} {good : List UUID} where
  forward : Attempt s a good → ValidQuery s a → ∀ {i} → i ∈ good → i ∈ A.scored a
  forward (ranked _ order) _ = ∈-resp-↭ order
  forward (fallback no _) valid = ⊥-elim (no valid)

  backward : Attempt s a good → ∀ {i} → i ∈ A.scored a → i ∈ good
  backward (ranked _ order) = ∈-resp-↭ (Perm.↭-sym order)
  backward (fallback _ none) {i} found with subst (i ∈_) none found
  ... | ()

  valid : Attempt s a good → A.scored a ≢ [] → ValidQuery s a
  valid (ranked proof _) _ = proof
  valid (fallback _ none) some = ⊥-elim (some none)

nonempty : ∀ {X : Set} {x : X} {xs} → x ∈ xs → xs ≢ []
nonempty () refl

cut : ∀ k bs → length (ids (take k bs)) ≤ k
cut zero bs = z≤n
cut (suc k) [] = z≤n
cut (suc k) (b ∷ bs) = s≤s (cut k bs)

rankBound : ∀ k vector words pref matched →
  length (ids (R.Fusion.rank vector words pref (just k) matched)) ≤ k
rankBound k vector words pref matched = cut k
  (R.Fusion.rank vector words pref nothing matched)

record Delivery (p : Standard) (f : Frame) (a : Search) : Set where
  s = Frame.snapshot f
  r = A.request a
  bs = candidates s a
  field
    good : List UUID
    bad : List Belief
    audit : I.Scan s bs good bad
    attempt : Attempt s a good
    provider : Frame.embeddingAvailable f ≡ true → Req.embeddingsEnabled r ≡ true →
      nonblank (Req.query r) ≡ true → bs ≢ [] → ValidQuery s a
    scoredOnce : R.unique (A.scored a) ≡ A.scored a
    matched : List Belief
    fusion : A.returned a ≡ ids (R.Fusion.rank (A.scored a)
      (R.tokenRanking (Standard.unicode p) (Req.query r) bs)
      (Req.preference r) (Req.limit r) matched)
    scopeCheck : All (λ i → i ∈ ids bs) (A.returned a)
    uniqueCheck : R.unique (A.returned a) ≡ A.returned a
    label : A.status a ≡ badge bs (A.scored a) bad
    meter : M.Meter (Standard.budget p) (A.cost a)

  includes : ValidQuery s a → Participates s a
  includes query b member row = forward attempt query (I.include audit member row)

  capCheck : ∀ k → Req.limit r ≡ just k → length (A.returned a) ≤ k
  capCheck k limit rewrite fusion | limit = rankBound k (A.scored a)
    (R.tokenRanking (Standard.unicode p) (Req.query r) bs) (Req.preference r) matched

  mechanics : Mechanical s a
  mechanics = record
    { includes = includes
    ; grounded = valid attempt
    ; excludes = λ i m → I.sound audit (backward attempt m)
    ; once = scoredOnce
    ; visible = λ i m → get scopeCheck m
    ; distinct = uniqueCheck
    ; limited = capCheck }

  coveredFull : ValidQuery s a → bs ≢ [] → Covered s (Req.project r) → Full s a
  coveredFull query some all = query , some , λ b m → all b m , includes query b m (all b m)

  scoredFull : A.scored a ≢ [] → bad ≡ [] → Full s a
  scoredFull scored none = coveredFull (valid attempt scored) (present bs refl scored)
    (I.clean (subst (I.Scan s bs good) none audit))
    where
    present : ∀ xs → bs ≡ xs → A.scored a ≢ [] → xs ≢ []
    present xs eq m refl = impossible (A.scored a) refl m
      where
      impossible : ∀ is → A.scored a ≡ is → is ≢ [] → ⊥
      impossible [] pr ne = ne refl
      impossible (i ∷ is) pr ne with Mechanical.excludes mechanics i (subst (i ∈_) (sym pr) (here refl))
      ... | b , found , _ with subst (b ∈_) eq found
      ...   | ()

  success : A.status a ≡ complete → Full s a
  success eq with completeOnly bs (A.scored a) bad (trans (sym label) eq)
    where
    completeOnly : ∀ xs ys zs → badge xs ys zs ≡ complete → ys ≢ [] × zs ≡ []
    completeOnly (_ ∷ _) (_ ∷ _) [] refl = (λ ()) , refl
    completeOnly (_ ∷ _) (_ ∷ _) (_ ∷ _) ()
  ... | some , none = scoredFull some none

  delivered : Full s a → A.status a ≡ complete
  delivered (query , some , all) = trans label (check bs (A.scored a) bad some
    (scored bs refl some) (cleanBad bad refl))
    where
    scored : ∀ xs → bs ≡ xs → xs ≢ [] → A.scored a ≢ []
    scored [] eq ne = ⊥-elim (ne refl)
    scored (b ∷ rest) eq ne = nonempty (proj₂ (all b (subst (b ∈_) (sym eq) (here refl))))
    cleanBad : ∀ xs → bad ≡ xs → xs ≡ []
    cleanBad [] eq = refl
    cleanBad (b ∷ rest) eq with I.reason audit (subst (b ∈_) (sym eq) (here refl))
    ... | found , broken = ⊥-elim (broken (proj₁ (all b found)))
    check : ∀ xs ys zs → xs ≢ [] → ys ≢ [] → zs ≡ [] → badge xs ys zs ≡ complete
    check [] _ _ ne _ _ = ⊥-elim (ne refl)
    check (_ ∷ _) [] _ _ ne _ = ⊥-elim (ne refl)
    check (_ ∷ _) (_ ∷ _) [] _ _ refl = refl

  serve : Frame.embeddingAvailable f ≡ true → Req.embeddingsEnabled r ≡ true →
    nonblank (Req.query r) ≡ true → bs ≢ [] → Covered s (Req.project r) → A.status a ≡ complete
  serve live enabled named some covered =
    delivered (coveredFull (provider live enabled named some) some covered)

  partial : ValidQuery s a → A.scored a ≢ [] → ¬ Full s a → A.status a ≡ degraded
  partial query scores incomplete = trans label (check bs (A.scored a) bad
    (poolPresent (A.scored a) refl scores) scores (λ none → incomplete (scoredFull scores none)))
    where
    poolPresent : ∀ is → A.scored a ≡ is → is ≢ [] → bs ≢ []
    poolPresent [] eq some = ⊥-elim (some refl)
    poolPresent (i ∷ is) eq some with Mechanical.excludes mechanics i (subst (i ∈_) (sym eq) (here refl))
    ... | b , found , _ = nonempty found
    check : ∀ xs ys zs → xs ≢ [] → ys ≢ [] → zs ≢ [] → badge xs ys zs ≡ degraded
    check [] _ _ ne _ _ = ⊥-elim (ne refl)
    check (_ ∷ _) [] _ _ ne _ = ⊥-elim (ne refl)
    check (_ ∷ _) (_ ∷ _) [] _ _ ne = ⊥-elim (ne refl)
    check (_ ∷ _) (_ ∷ _) (_ ∷ _) _ _ _ = refl

  offline : bs ≢ [] → A.scored a ≡ [] → A.status a ≡ unavailable
  offline some none = trans label (check bs (A.scored a) some none)
    where
    check : ∀ xs ys → xs ≢ [] → ys ≡ [] → badge xs ys bad ≡ unavailable
    check [] _ ne _ = ⊥-elim (ne refl)
    check (_ ∷ _) [] _ refl = refl

  noRows : A.status a ≡ empty → bs ≡ []
  noRows eq = check bs (A.scored a) bad (trans (sym label) eq)
    where
    check : ∀ xs ys zs → badge xs ys zs ≡ empty → xs ≡ []
    check [] _ _ _ = refl
    check (_ ∷ _) [] _ ()
    check (_ ∷ _) (_ ∷ _) [] ()
    check (_ ∷ _) (_ ∷ _) (_ ∷ _) ()

  vacant : bs ≡ [] → A.status a ≡ empty
  vacant none = trans label (cong (λ xs → badge xs (A.scored a) bad) none)
```
