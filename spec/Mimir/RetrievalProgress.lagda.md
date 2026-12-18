# Why a search finishes even when the graph has cycles

Suppose A links to B, and B links back to A. Counting outstanding
lookups alone fails as a termination argument. A single reply could
add a hundred neighbors. Counting hops and stopping after a fixed
number would silently lose reachable beliefs.

We assume each call receives a reply and only finitely many replies
introduce previously unseen eligible identities during this search.
A finite snapshot satisfies that bound because `appendNew` keeps every
admitted identity in the matched list. The bound may vary by search.
It never reaches the application as a limit. A service that keeps
inventing new identities forever is outside this guarantee.

`Growth` charges a reply once if it adds any identities. A duplicate,
a hidden belief and an empty result all leave the budget unchanged.
The charge is calculated from the actual filter and deduplication step.

```agda
{-# OPTIONS --safe #-}
module Mimir.RetrievalProgress where

open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_; _++_; filterᵇ; map)
open import Data.List.Properties using (++-identityʳ)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc; zero)
open import Data.Product using (_,_; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.UUIDGroups using (UUID)
open import Mimir.Text using (Text; nonblank)
open import Mimir.DocumentQuery using (usableVector)
open import Mimir.RetrievalProtocol
import Mimir.RetrievalRanking as R
import Mimir.CandidateGraph as G

data Growth : ℕ → List UUID → ℕ → Set where
  same : ∀ {n} → Growth n [] n
  new : ∀ {n id ids} → Growth (suc n) (id ∷ ids) n

allowed : ℕ → (s : State) → Reply s → ℕ → Set
allowed n (neighbors c p _ _ _ _) (inj₂ rows) m = Growth n (proj₂
  (appendNew (Context.matched c) (filterᵇ (R.eligible (just p) (Context.superseded c)) rows))) m
allowed n _ _ m = n ≡ m

data Active : State → Set where
  overlayRead : ∀ {r} → Active (overlay r)
  beliefRead : ∀ {r rs} → Active (beliefs r rs)
  embeddingRead : ∀ {r} → Active (embedding r)
  refreshOverlayRead : ∀ {r x} → Active (refreshOverlay r x)
  refreshRowsRead : ∀ {r x rs} → Active (refreshRows r x rs)
  vectorRead : ∀ {r rs bs ts v} → Active (vectorQuery r rs bs ts v)
  closureRead : ∀ {c i ss} → Active (closure c i ss)
  neighborRead : ∀ {c p i ss fs ns} → Active (neighbors c p i ss fs ns)
```

Both public searches use this induction principle. Each supplies its
own behavior on completion, failure and a pending read. For example,
learning context still has to fetch patterns after ranking. `Active`
prevents a proof from pretending that a terminal result needs another
reply.

Within one seed, `front` consumes the current frontier. When it empties,
`queue` moves the next frontier across and consumes its head. A reply
with fresh identities can resume with arbitrary queues because `grow`
has a strictly smaller growth bound. When both queues empty, `seeds`
consumes the next seed. Unscoped search needs at most one closure read.

```agda
module Walk (unicode : R.Unicode) (P : ℕ → State → Set)
  (end : ∀ n result → P n (finished result))
  (error : ∀ n msg → P n (failed msg))
  (read : ∀ {s n} → Active s →
    (∀ x m → allowed n s x m → P m (Run.advance unicode s x)) → P n s) where
  open Run unicode

  AllQueues : ℕ → Set
  AllQueues n = ∀ c p i ss fs ns → P n (neighbors c p i ss fs ns)

  module Drain (n : ℕ) (grow : ∀ {i ids m} → Growth n (i ∷ ids) m → AllQueues m)
               (ss : List UUID) (empty : ∀ c → P n (seed c ss)) where
    hop : ∀ fs ns → (∀ c p → P n (nextHop c p ss fs ns)) →
      ∀ c p i → P n (neighbors c p i ss fs ns)
    hop fs ns resume c p i = read neighborRead step
      where
      s = neighbors c p i ss fs ns
      step : ∀ x m → allowed n s x m → P m (advance s x)
      step (inj₁ msg) m _ = error m msg
      step (inj₂ rows) m ok with appendNew (Context.matched c)
        (filterᵇ (R.eligible (just p) (Context.superseded c)) rows)
      ... | matched , [] with ok
      ...   | same rewrite ++-identityʳ ns = resume (record c { matched = matched }) p
      step (inj₂ rows) m ok | matched , (j ∷ js) = fresh fs ns (grow {i = j} {ids = js} ok)
        where
        fresh : ∀ fs ns → AllQueues m → P m (nextHop (record c { matched = matched }) p ss fs (ns ++ (j ∷ js)))
        fresh (k ∷ ks) ns all = all _ p k ss ks (ns ++ (j ∷ js))
        fresh [] (k ∷ ks) all = all _ p k ss (ks ++ (j ∷ js)) []
        fresh [] [] all = all _ p j ss js []

    front : ∀ ns → (∀ c p → P n (nextHop c p ss [] ns)) →
      ∀ fs c p i → P n (neighbors c p i ss fs ns)
    front ns resume [] = hop [] ns resume
    front ns resume (j ∷ js) = hop (j ∷ js) ns (λ c p → front ns resume js c p j)

    queue : ∀ ns fs c p i → P n (neighbors c p i ss fs ns)
    queue [] = front [] (λ c _ → empty c)
    queue (j ∷ js) = front (j ∷ js) (λ c p → front [] (λ c′ _ → empty c′) js c p j)

  traverse : ∀ n → (∀ {i ids m} → Growth n (i ∷ ids) m → AllQueues m) → AllQueues n
  traverse n grow c p i ss fs ns = Drain.queue n grow ss (seeds ss) ns fs c p i
    where
    seeds : ∀ ss c → P n (seed c ss)
    seeds [] c = end n _
    seeds (j ∷ js) c with Request.project (Context.requestValue c)
    ... | just p = Drain.queue n grow js (seeds js) [] [] c p j
    ... | nothing with Batch.covered c
    ...   | true = end n _
    ...   | false = read closureRead λ { (inj₁ msg) m _ → error m msg ; (inj₂ links) m _ → end m _ }

  queues : ∀ n → AllQueues n
  queues zero = traverse zero (λ ())
  queues (suc n) = traverse (suc n) λ { new → queues n }

  startSeeds : ∀ n ss c → P n (seed c ss)
  startSeeds n [] c = end n _
  startSeeds n (i ∷ ss) c with Request.project (Context.requestValue c)
  ... | just p = queues n c p i ss [] []
  ... | nothing with Batch.covered c
  ...   | true = end n _
  ...   | false = read closureRead λ { (inj₁ msg) m _ → error m msg ; (inj₂ links) m _ → end m _ }

  rank : ∀ n r rs bs ts vs status → P n (seeded r rs bs ts vs status)
  rank n r rs bs ts vs status = startSeeds n
    (map G.BeliefValues.identity matched) (context r rs ts vs matched bs status)
    where matched = R.materialize (R.unique (ts ++ vs)) bs

  vector : ∀ n r rs bs ts v → P n (vectorQuery r rs bs ts v)
  vector n r rs bs ts v = read vectorRead λ
    { (inj₁ msg) m _ → error m msg
    ; (inj₂ vs) m _ → rank m r rs bs ts
      (filterᵇ (λ i → R.member i (map G.BeliefValues.identity bs)) vs) performed }

  resumePlan : ∀ n r rs bs ts x → ∀ m → n ≡ m → P m (resume r rs bs ts x)
  resumePlan n r rs bs ts (inj₁ why) m _ = rank m r rs bs ts [] (notAvailable why)
  resumePlan n r rs bs ts (inj₂ []) m _ = rank m r rs bs ts [] (notAvailable invalidVectorReply)
  resumePlan n r rs bs ts (inj₂ (_ ∷ _ ∷ _)) m _ = rank m r rs bs ts [] (notAvailable invalidVectorReply)
  resumePlan n r rs bs ts (inj₂ (v ∷ [])) m _ with usableVector v
  ... | true = vector m r rs bs ts v
  ... | false = rank m r rs bs ts [] (notAvailable invalidVectorReply)

  afterRefresh : ∀ n r rs x bs → P n (refreshed r rs x bs)
  afterRefresh n r rs x [] = end n _
  afterRefresh n r rs x bs@(_ ∷ _) = resumePlan n r rs bs (R.tokenRanking unicode (Request.query r) bs) x n refl

  embed : ∀ n r → P n (embedding r)
  embed n r = read embeddingRead λ x m _ → read refreshOverlayRead λ
    { (inj₁ msg) k _ → error k msg
    ; (inj₂ rs) k _ → read refreshRowsRead λ
      { (inj₁ msg) j _ → error j msg
      ; (inj₂ bs) j _ → afterRefresh j r rs x (filterᵇ (R.eligible (Request.project r) rs) bs) } }

  loadRows : ∀ n r rs bs → P n (loaded r rs bs)
  loadRows n r rs [] = end n _
  loadRows n r rs bs@(_ ∷ _) with nonblank (Request.query r) | Request.embeddingsEnabled r
  ... | false | _ = rank n r rs bs [] [] (notAvailable unsupportedQuery)
  ... | true | true = embed n r
  ... | true | false = rank n r rs bs (R.tokenRanking unicode (Request.query r) bs) [] _

  begin : ∀ n r → P n (overlay r)
  begin n r = read overlayRead λ
    { (inj₁ msg) m _ → error m msg
    ; (inj₂ rs) m _ → read beliefRead λ
      { (inj₁ msg) k _ → error k msg
      ; (inj₂ bs) k _ → loadRows k r rs (filterᵇ (R.eligible (Request.project r) rs) bs) } }
```

## One observation boundary for the whole answer

A review can supersede A and introduce B while search is waiting for
an embedding. Reading the old overlay and then the new beliefs can
return both. Every result uses a single snapshot for eligibility,
ranking, neighbors, citations, procedures, provenance and assessments.
A lock across a network call would stall other work. Instead a first
read may decide whether the query needs an embedding. If it does,
close the read before contacting the provider. Keep only the provider
reply, which depends on the query. Reopen a snapshot and recompute
eligibility from scratch, even on provider failure. When no embedding
is needed the first read can serve as the final snapshot.

The state index below is the database observation. Every answer component
must have this index. No preflight rows pass through the provider state.
`consistent` applies to an arbitrary number of reads, including late
graph and evidence lookups. A failed read aborts that answer.

```agda
import Data.Empty

module Snapshot (World : Set) where
  data Stage : Set where
    examining : World → Stage
    awaitingProvider : Stage
    selecting : World → Stage

  data Step : Stage → Stage → Set where
    reuse : ∀ w → Step (examining w) (selecting w)
    release : ∀ w → Step (examining w) awaitingProvider
    reopen : ∀ w → Step awaitingProvider (selecting w)

  data Reads : Stage → List World → Set where
    ready : ∀ w → Reads (selecting w) []
    observe : ∀ w {ws} → Reads (selecting w) ws → Reads (selecting w) (w ∷ ws)

  consistent : ∀ w first rest → Reads (selecting w) (first ∷ rest) →
    Data.Product._×_ (first ≡ w) (Reads (selecting w) rest)
  consistent w .w rest (observe .w tail) = refl , tail

  providerHasNoRows : ∀ ws → Reads awaitingProvider ws → Data.Empty.⊥
  providerHasNoRows ws ()
```
