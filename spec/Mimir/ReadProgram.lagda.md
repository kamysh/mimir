# How is an answer built?

A provider produces a receipt or explains why it cannot supply one.
The physical read orders the good owners from the scoped scan. Freeze
that distance order for the same encoder, inputs and snapshot, including
the database's order among ties. Never freeze token scores, the fused
order or the expected answer. A complete vector leg already seeds every
eligible belief. Expansion can add no new identity in that case. With
missing vectors, lexical and graph evidence can add scoped seeds.

The result is computed from compact rows. The proof named `exactSelection`
compares all positions against fusion on full beliefs, even for partial
reads. Never reorder ties or cut to the requested page before fusion.

Every instruction below produces its own search record. There is no
instruction that takes a status, a returned list, or an elapsed total
from the caller. A mutation of the actual ranking has to preserve scope
and uniqueness for arbitrary seed lists.

```agda
{-# OPTIONS --safe #-}
module Mimir.ReadProgram where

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

import Mimir.SearchProjection as Compact
import Mimir.IndexAudit as I
import Mimir.ServiceQueue as Jobs
import Mimir.CandidateRegistry as Registry
import Mimir.ReviewPreparationPublication as P
import Mimir.LearningCandidates as LC
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List using (_++_)
open import Mimir.Text using (nonblank)
import Mimir.RankingIntegrity as K
import Mimir.Allowance as Budget
import Mimir.SearchDelivery as D
import Data.List.Relation.Binary.Permutation.Propositional as Perm
module Req = Q.Request

Order = Snapshot → Q.Request → List UUID

rows : Snapshot → Q.Request → List Belief
rows s r = pool (Snp.store s) (Req.project r)

tokens : Standard → Snapshot → Q.Request → List UUID
tokens p s r = R.tokenRanking (Standard.unicode p) (Req.query r) (rows s r)

fullSeeds : Standard → Snapshot → Q.Request → List UUID → List Belief
fullSeeds p s r scores = R.materialize (R.unique (tokens p s r ++ scores)) (rows s r)

requestOn : Q.Request → Set
requestOn r = Req.embeddingsEnabled r ≡ true × nonblank (Req.query r) ≡ true

data Response (dbOrder : Order) (s : Snapshot) (up : Bool) (r : Q.Request)
              (good : List UUID) : Maybe Receipt → List UUID → Set where
  answer : ∀ receipt → requestOn r → Receipt.input receipt ≡ Req.query r →
    Receipt.model receipt ≡ Snp.encoder s → Compatible (Snp.encoder s) (Receipt.output receipt) →
    good Perm.↭ dbOrder s r → Response dbOrder s up r good (just receipt) (dbOrder s r)
  unavailable : ¬ (up ≡ true × requestOn r × rows s r ≢ []) →
    Response dbOrder s up r good nothing []

data Expansion (p : Standard) (s : Snapshot) (r : Q.Request) (vs : List UUID) :
               Maybe Receipt → List Belief → List Belief → Set where
  allSeeds : ∀ receipt → Expansion p s r vs (just receipt) [] (fullSeeds p s r vs)
  incomplete : ∀ receipt b bs extra → Expansion p s r vs receipt (b ∷ bs) extra
  lexical : ∀ extra → Expansion p s r vs nothing [] extra

record Read (p : Standard) (dbOrder : Order) (s : Snapshot) (up : Bool) : Set where
  field
    request : Q.Request
    primary : K.Simple (ids (rows s request))
    owners : List UUID
    holes : List Belief
    scan : I.Scan s (rows s request) owners holes
    receipt : Maybe Receipt
    scores : List UUID
    provider : Response dbOrder s up request owners receipt scores
    seeds : List Belief
    expand : Expansion p s request scores receipt holes seeds
    inputs : K.Seeds (rows s request) seeds
    work : Budget.Plan (Standard.budget p)

  ranked = R.Fusion.rank scores (tokens p s request) (Req.preference request) (Req.limit request) seeds

  projected = Compact.scopeRows (Snp.store s) (Req.project request)
  samePool : projected ≡ map Compact.thin (rows s request)
  samePool = Compact.eligible (Req.project request) (retired (Snp.store s)) (S.beliefs (Snp.store s))

  examined : Compact.visits scan ≡ ids projected
  examined = trans (Compact.onePass scan)
    (sym (trans (cong ids samePool) (Compact.owners (rows s request))))

  projectedTokens = R.tokenRanking (Standard.unicode p) (Req.query request)
    projected
  selected = ids (R.Fusion.rank scores projectedTokens (Req.preference request)
    (Req.limit request) (map Compact.thin seeds))

  exactSelection : selected ≡ ids ranked
  exactSelection = trans
    (Compact.fusion scores projectedTokens (Req.preference request) (Req.limit request) seeds)
    (cong (λ ts → ids (R.Fusion.rank scores ts (Req.preference request) (Req.limit request) seeds))
      (trans (cong (R.tokenRanking (Standard.unicode p) (Req.query request)) samePool)
        (Compact.lexical (Standard.unicode p) (Req.query request) (rows s request))))

  run : Search
  run = record
    { request = request ; queryReceipt = receipt ; scored = scores
    ; returned = selected ; status = D.badge (rows s request) scores holes
    ; cost = Budget.charge work }

  response : ∀ {m vs} → Response dbOrder s up request owners m vs →
    D.Attempt s (record run { queryReceipt = m ; scored = vs }) owners
  response (answer item (enabled , named) text encoder usable perm) =
    D.ranked (item , refl , enabled , named , text , encoder , usable) perm
  response (unavailable _) = D.fallback (λ { (_ , () , _) }) refl

  fetch : ∀ {m vs} → Response dbOrder s up request owners m vs →
    up ≡ true → requestOn request → rows s request ≢ [] →
    ValidQuery s (record run { queryReceipt = m ; scored = vs })
  fetch (answer item (enabled , named) text encoder usable perm) _ _ _ =
    item , refl , enabled , named , text , encoder , usable
  fetch (unavailable off) live active some = ⊥-elim (off (live , active , some))

  once : ∀ {m vs} → Response dbOrder s up request owners m vs → K.Simple vs
  once (answer _ _ _ _ _ perm) = K.move perm (K.scanned scan primary)
  once (unavailable _) = K.nil

  integrity : K.Seeds (rows s request) ranked
  integrity = K.rank scores (tokens p s request) (Req.preference request) (Req.limit request) seeds inputs

  deliver : ∀ f → Frame.snapshot f ≡ s → Frame.embeddingAvailable f ≡ up → D.Delivery p f run
  deliver f eq live = record
      { good = owners ; bad = holes
      ; audit = subst (λ u → I.Scan u (rows u request) owners holes) (sym eq) scan
      ; attempt = subst (λ u → D.Attempt u run owners) (sym eq) (response provider)
      ; provider = λ on enabled named some → subst (λ u → ValidQuery u run) (sym eq)
          (fetch provider (trans (sym live) on) (enabled , named)
            (λ none → some (trans (cong (λ u → rows u request) eq) none)))
      ; scoredOnce = K.once (once provider)
      ; matched = seeds
      ; fusion = trans exactSelection (cong (λ u → ids (R.Fusion.rank scores (tokens p u request)
          (Req.preference request) (Req.limit request) seeds)) (sym eq))
      ; scopeCheck = subst (All (λ i → i ∈ ids (rows (Frame.snapshot f) request))) (sym exactSelection) (subst (λ u → All (λ i → i ∈ ids (rows u request)) (ids ranked))
          (sym eq) (K.Seeds.owned integrity))
      ; uniqueCheck = subst (λ xs → R.unique xs ≡ xs) (sym exactSelection) (K.once (K.Seeds.simple integrity))
      ; label = cong (λ u → D.badge (rows u request) scores holes) (sym eq)
      ; meter = Budget.meter work }
```

## What can vary between repetitions?

For a ready case the physical distance order, the lexical projection and
the complete set of materialized seeds fix the fusion inputs. The lemma
below derives this from the scan and the provider response. No comparison
against a successful test run is involved.

```agda
  ready : up ≡ true → requestOn request → rows s request ≢ [] →
    Covered s (Req.project request) →
    scores ≡ dbOrder s request × seeds ≡ fullSeeds p s request (dbOrder s request)
  ready live on some clean = inspect scan provider expand
    where
    inspect : ∀ {bad m vs bs} → I.Scan s (rows s request) owners bad →
      Response dbOrder s up request owners m vs → Expansion p s request vs m bad bs →
      vs ≡ dbOrder s request × bs ≡ fullSeeds p s request (dbOrder s request)
    inspect _ (unavailable off) _ = ⊥-elim (off (live , on , some))
    inspect _ (answer _ _ _ _ _ _) (allSeeds _) = refl , refl
    inspect pass (answer _ _ _ _ _ _) (incomplete _ b _ _) with I.reason pass (here refl)
    ... | present , gap = ⊥-elim (gap (clean b present))
```
