# Can a release predict its benchmark behavior?

Freeze the corpus, labels, cutoff and database distance order. The database
order belongs to the provider and database boundary. Token matches, candidate
materialization, fusion, truncation and grading belong to Mimir. Compute all
of them. In particular the application cannot submit a list of approved
answers or choose an alternative after seeing a result.

A benchmark is a separate release decision. It must be possible to fail it.
A request can ask for two distinct answers at position one, or the provider
can put unrelated material first. No theorem can make arbitrary human
labels true. The checker returns either a failure naming a specific case or
an approval computed before running the installation. Failure is never
handled by removing a search from the observed history.

```agda
{-# OPTIONS --safe #-}
module Mimir.Workload where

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
import Mimir.ReadProgram as Read
import Mimir.ReleaseEvidence as Release
open import Data.Nat using (_≤?_)
open import Data.Nat.Properties using (≤-total)
open import Relation.Nullary using (yes; no; Dec)
open import Mimir.CommitAudit using (get)
open import Relation.Binary.PropositionalEquality using (cong₂; subst₂)

module Fixed (p : Standard) (order : Read.Order) where
  prediction : Snapshot → Q.Request → List UUID
  prediction s r = ids (R.Fusion.rank (order s r) (Read.tokens p s r)
    (Q.Request.preference r) (Q.Request.limit r) (Read.fullSeeds p s r (order s r)))

  Credit : Case → List UUID → Set
  Credit c answer = Standard.numerator p * length (Case.expected c) ≤
    Standard.denominator p * length
      (filterᵇ (λ i → R.member i (take (Case.k c) answer)) (Case.expected c))

  Grade : Case → Set
  Grade c = Credit c (prediction (Case.snapshot c) (Case.request c))

  decide : ∀ c → Dec (Grade c)
  decide c = (Standard.numerator p * length (Case.expected c)) ≤?
    (Standard.denominator p * length (filterᵇ
      (λ i → R.member i (take (Case.k c) (prediction (Case.snapshot c) (Case.request c))))
      (Case.expected c)))

  Failed : List Case → Set
  Failed cases = Σ Case λ c → c ∈ cases × ¬ Grade c

  check : ∀ cases → Failed cases ⊎ All Grade cases
  check [] = inj₂ []
  check (c ∷ cs) with decide c
  ... | no missed = inj₁ (c , here refl , missed)
  ... | yes pass with check cs
  ...   | inj₁ (d , m , bad) = inj₁ (d , there m , bad)
  ...   | inj₂ rest = inj₂ (pass ∷ rest)

  -- The fixture contains the exact text, model and vectors. Derive
  -- coverage by traversing its declared rows, independently of any execution.
  Fixture : Case → Set
  Fixture c = Σ (List UUID) λ good →
    I.Scan (Case.snapshot c) (Read.rows (Case.snapshot c) (Case.request c)) good []

  record Inputs : Set where
    field
      fixtures : All Fixture (Standard.corpus p)

    ready : ∀ c → c ∈ Standard.corpus p →
      Covered (Case.snapshot c) (Q.Request.project (Case.request c))
    ready c selected = I.clean (proj₂ (get fixtures selected))

  exact : ∀ {s up} (program : Read.Read p order s up) c →
    s ≡ Case.snapshot c → Read.Read.request program ≡ Case.request c →
    up ≡ true → Covered (Case.snapshot c) (Q.Request.project (Case.request c)) →
    Search.returned (Read.Read.run program) ≡ prediction (Case.snapshot c) (Case.request c)
  exact {s} program c same req live clean = trans actual (cong₂ prediction same req)
    where
    module X = Read.Read program
    on : Read.requestOn X.request
    on = subst Read.requestOn (sym req) (Case.semantic c , Case.named c)
    some : Read.rows s X.request ≢ []
    some emptyPool = Release.hasPool c (trans (sym (cong₂ Read.rows same req)) emptyPool)
    fixed = X.ready live on some
      (subst₂ (λ t r → Covered t (Q.Request.project r)) (sym same) (sym req) clean)
    actual : Search.returned X.run ≡ prediction s X.request
    actual = trans X.exactSelection (cong₂ (λ vs bs → ids (R.Fusion.rank vs (Read.tokens p s X.request)
      (Q.Request.preference X.request) (Q.Request.limit X.request) bs)) (proj₁ fixed) (proj₂ fixed))
```

## Which profiles may drive the service?

Run the finite check once before admitting a profile. A benchmark that
requires two distinct hits in one slot at full recall is impossible.
Reject such a profile with its failing case. No request or bad answer
can be removed from a trace to make the profile pass. The only input
about relevance is the independent benchmark and its frozen database.

```agda
  verdict : ∀ {cs} → Failed cs ⊎ All Grade cs → Set
  verdict (inj₁ _) = ⊥
  verdict (inj₂ _) = ⊤

  extract : ∀ {cs} (x : Failed cs ⊎ All Grade cs) → verdict x → All Grade cs
  extract (inj₁ _) ()
  extract (inj₂ gs) _ = gs

  record Profile : Set where
    field
      fixture : Inputs
      admitted : verdict (check (Standard.corpus p))

    grades : All Grade (Standard.corpus p)
    grades = extract (check (Standard.corpus p)) admitted

  admit : Inputs → Failed (Standard.corpus p) ⊎ Profile
  admit input = choose (check (Standard.corpus p)) refl
    where
    choose : ∀ x → check (Standard.corpus p) ≡ x → Failed (Standard.corpus p) ⊎ Profile
    choose (inj₁ bad) _ = inj₁ bad
    choose (inj₂ _) eq = inj₂ record { fixture = input ; admitted = subst verdict (sym eq) tt }
```
