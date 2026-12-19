# Can sorting add a result?

Use one occurrence of a database identity at most once. Each seed or
graph hit must come from the scope-filtered pool. An insertion moves a
single element past zero or more predecessors. The structural proof
works for any comparison, including ties. Consequently a change to
ranking that duplicates or fabricates an identity breaks the derivation
even if recall happens to improve. The cutoff is a prefix of this
permutation. This proof needs no floating-point ordering axiom.

```agda
{-# OPTIONS --safe #-}
module Mimir.RankingIntegrity where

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
open import Mimir.UUIDGroups using (_≟UUID_)
open import Relation.Nullary using (yes; no)
open import Data.Bool using (not)
import Data.Float.Base as Float
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭; All-resp-↭)

data Simple : List UUID → Set where
  nil : Simple []
  fresh : ∀ {x xs} → ¬ (x ∈ xs) → Simple xs → Simple (x ∷ xs)

miss : ∀ {x xs} → ¬ (x ∈ xs) → R.member x xs ≡ false
miss {xs = []} absent = refl
miss {x} {y ∷ ys} absent with x ≟UUID y
... | yes eq = ⊥-elim (absent (here eq))
... | no _ = miss (λ m → absent (there m))

unchanged : ∀ seen xs → Simple xs → (∀ i → i ∈ xs → ¬ (i ∈ seen)) →
  R.uniqueFrom seen xs ≡ xs
unchanged seen [] nil apart = refl
unchanged seen (x ∷ xs) (fresh noX tail) apart rewrite miss (apart x (here refl)) =
  cong (x ∷_) (unchanged (x ∷ seen) xs tail λ where
    _ m (here refl) → noX m
    i m (there past) → apart i (there m) past)

once : ∀ {xs} → Simple xs → R.unique xs ≡ xs
once {xs} proof = unchanged [] xs proof (λ i m ())

move : ∀ {xs ys} → xs Perm.↭ ys → Simple xs → Simple ys
move Perm.refl clean = clean
move (Perm.prep x p) (fresh noX rest) =
  fresh (λ m → noX (∈-resp-↭ (Perm.↭-sym p) m)) (move p rest)
move (Perm.swap x y p) (fresh noX (fresh noY rest)) =
  fresh (λ { (here refl) → noX (here refl) ; (there m) → noY (∈-resp-↭ (Perm.↭-sym p) m) })
    (fresh (λ m → noX (there (∈-resp-↭ (Perm.↭-sym p) m))) (move p rest))
move (Perm.trans p q) clean = move q (move p clean)

insert : ∀ before b bs → (B.identity b ∷ ids bs) Perm.↭ ids (R.insert before b bs)
insert before b [] = Perm.refl
insert before b (c ∷ cs) with before b c
... | true = Perm.refl
... | false = Perm.trans (Perm.swap _ _ Perm.refl) (Perm.prep _ (insert before b cs))

sort : ∀ before bs → ids bs Perm.↭ ids (R.sort before bs)
sort before [] = Perm.refl
sort before (b ∷ bs) = Perm.trans (Perm.prep _ (sort before bs)) (insert before b (R.sort before bs))

prefix : ∀ k bs i → i ∈ ids (take k bs) → i ∈ ids bs
prefix zero _ i ()
prefix (suc k) (b ∷ bs) i (here eq) = here eq
prefix (suc k) (b ∷ bs) i (there m) = there (prefix k bs i m)

cut : ∀ k bs → Simple (ids bs) → Simple (ids (take k bs))
cut zero bs clean = nil
cut (suc k) [] clean = nil
cut (suc k) (b ∷ bs) (fresh noB rest) =
  fresh (λ m → noB (prefix k bs _ m)) (cut k bs rest)

takeScope : ∀ {P : UUID → Set} k bs → All P (ids bs) → All P (ids (take k bs))
takeScope zero bs scoped = []
takeScope (suc k) [] scoped = []
takeScope (suc k) (b ∷ bs) (bIn ∷ rest) = bIn ∷ takeScope k bs rest

record Seeds (pool matched : List Belief) : Set where
  field
    owned : All (λ i → i ∈ ids pool) (ids matched)
    simple : Simple (ids matched)

truncate : ∀ {pool} k bs → Seeds pool bs → Seeds pool (R.cap k bs)
truncate nothing bs seeds = seeds
truncate (just k) bs record { owned = scope ; simple = clean } =
  record { owned = takeScope k bs scope ; simple = cut k bs clean }

rank : ∀ {pool} vs ts pref k bs → Seeds pool bs → Seeds pool (R.Fusion.rank vs ts pref k bs)
rank vs ts pref k bs seeds = truncate k (R.sort before bs) record
  { owned = All-resp-↭ (sort before bs) (Seeds.owned seeds)
  ; simple = move (sort before bs) (Seeds.simple seeds) }
  where
  score = R.Fusion.scores vs ts (R.priorRanking bs) (R.typeRanking pref bs)
  before = λ b c → not (R.Fusion.get (B.identity b) score Float.<ᵇ R.Fusion.get (B.identity c) score)

-- Scan never duplicates an owner when the underlying primary key is unique.
scanned : ∀ {s bs good bad} → I.Scan s bs good bad → Simple (ids bs) → Simple good
scanned I.end _ = nil
scanned (I.fix gap rest) (fresh _ clean) = scanned rest clean
scanned (I.use {b = head} {good = tail} row rest) (fresh absent clean) = fresh check (scanned rest clean)
  where
  inIDs : ∀ {b xs} → b ∈ xs → B.identity b ∈ ids xs
  inIDs (here refl) = here refl
  inIDs (there m) = there (inIDs m)
  check : ¬ (B.identity head ∈ tail)
  check m with I.sound rest m
  ... | b , found , eq , indexed = absent (subst (_∈ _) eq (inIDs found))
```
