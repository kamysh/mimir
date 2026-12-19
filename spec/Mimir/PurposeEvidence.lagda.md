# What the existing rules establish

A release needs a derivation of all eight requirements for every supported
history and evidence that its measured workload actually ran. Here we use
the existing transitions directly. A proof that one transition preserves
nodes does not by itself cover a migration. A counterexample to a local
implication is also distinct from a proof of reachability from an empty
installation.

```agda
{-# OPTIONS --safe #-}
module Mimir.PurposeEvidence where

open import Mimir.Purpose
open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; _≤_; suc; zero)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Maybe using (nothing; just)
open import Data.Sum using (inj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Mimir.UUIDGroups using (UUID)
import Mimir.ApplicationStore as S
import Mimir.Reembedding as Repair
import Mimir.ReviewBeliefPreparation as New
import Mimir.ReviewLedger as Ledger
import Mimir.RetrievalRanking as R
import Mimir.RetrievalProtocol as Q
import Mimir.DocumentQuery as D
import Mimir.CandidateGraph as G

open import Data.Bool using (true)
import Mimir.LearningStore as L
module A = ApplicationCorrectness
```

## What can already be carried forward

For an arbitrary prepared batch the repair preserves the actual node list.
Its keys equal the preparation indices. Every input selected for preparation
has a corresponding stored row afterwards. For a **new** review belief
the existing preparation law supplies both a vector and a ground. An existing
identity cannot use the absence premise. Neither result identifies the
encoder behind a historical vector.

```agda
nodesSurviveRepair : ∀ is (m : Repair.PreparedVectors is) w →
  S.nodes (Repair.publish m w) ≡ S.nodes w
nodesSurviveRepair = Repair.beliefValuesUnchanged

open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)

preparedRow : ∀ {is} (m : Repair.PreparedVectors is) i → i ∈ is →
  Σ S.Vector (λ v → (i , v) ∈ Repair.rows m)
preparedRow Repair.none i ()
preparedRow (Repair.prepared j js t x xs m) .j (here refl) = (x ∷ xs) , here refl
preparedRow (Repair.prepared j js t x xs m) i (there later) with preparedRow m i later
... | v , found = v , there found

storedAfterRepair : ∀ {is} (m : Repair.PreparedVectors is) w i → i ∈ is →
  Σ S.Vector (λ v → (i , v) ∈ W.beliefVectors (Repair.publish m w))
storedAfterRepair m w i member with preparedRow m i member
... | v , found = v , ∈-++⁺ˡ found

newPublication : ∀ before proposed materials → New.Complete before proposed materials →
  ∀ b → b ∈ S.beliefs proposed → R.lookup (B.identity b) (S.beliefs before) ≡ nothing →
  Σ S.Vector (λ v → (B.identity b , v) ∈ W.beliefVectors (New.publish materials proposed))
newPublication before proposed materials proof b present fresh
  with New.allNewBeliefsPrepared before proposed materials proof b present fresh
... | m , stored , grounded = _ , stored

reviewHistory : ∀ i w request applied row → row ∈ Ledger.World.histories w i →
  row ∈ Ledger.World.histories (Ledger.append i w request applied) i
reviewHistory = Ledger.historyRetained
```

## Two ways the older guarantees fall short

Changing every component of every vector while preserving the identity
column cannot change the old repair selection. This includes stale and
zero vectors. The argument holds for any store and any replacement rows.
If all rows for an eligible belief are unusable, no receipt can manufacture
coverage. A missing row is included by the empty elimination principle.

```agda
-- Kept here only to state the defect in the previous policy.
open import Data.Bool using (not)
open import Data.List using (filterᵇ)
legacyMissing : S.World → List UUID
legacyMissing before = R.unique (map G.BeliefValues.identity
  (filterᵇ (λ belief → not (R.member (G.BeliefValues.identity belief)
    (map proj₁ (S.World.beliefVectors before)))) (S.beliefs before)))

selectionBlindToValues : ∀ w replacements →
  map proj₁ replacements ≡ map proj₁ (W.beliefVectors w) →
  legacyMissing (record w { beliefVectors = replacements }) ≡ legacyMissing w
selectionBlindToValues w replacements same rewrite same = refl

unusableExcludesIndex : ∀ s b →
  (∀ v → (B.identity b , v) ∈ W.beliefVectors (Snp.store s) → ¬ Compatible (Snp.encoder s) v) →
  ¬ Indexed s b
unusableExcludesIndex s b unusable indexed =
  unusable _ (Indexed.stored indexed) (Indexed.usable indexed)

missingExcludesIndex : ∀ s b →
  (∀ v → ¬ ((B.identity b , v) ∈ W.beliefVectors (Snp.store s))) → ¬ Indexed s b
missingExcludesIndex s b absent indexed = absent _ (Indexed.stored indexed)
```

When no token matches, an empty vector reply still finishes the request.
The former protocol labelled it performed. The current protocol propagates
a missing-index explanation even when there are no lexical results.

```agda
module Legacy (u : R.Unicode) where
  module Run = Q.Run u

  emptyReply : ∀ r retiredIDs b bs v →
    Run.advance (Q.vectorQuery r retiredIDs (b ∷ bs) [] v) (inj₂ []) ≡
    Q.finished (Q.report (Q.Request.query r)
      (R.Fusion.rank [] [] (Q.Request.preference r) (Q.Request.limit r) []) (Q.notAvailable Q.noScores))
  emptyReply r retiredIDs b bs v = refl

capEmpty : ∀ {X : Set} limit → R.cap {X} limit [] ≡ []
capEmpty nothing = refl
capEmpty (just zero) = refl
capEmpty (just (suc k)) = refl
```

## Does the application's database contract exclude that reply?

A database can correctly report an empty vector set. Erasing the vector
column leaves eligibility unchanged. The receipt scan must then place
every eligible item into repair. The query itself still needs compatible
dimensions. No choice of external receipt can supply the missing stored row.
This is a transition law, independent of how the installation reached this state.

```agda
import Mimir.ApplicationProtocol as AP
import Data.List.Relation.Binary.Permutation.Propositional as Perm

erase : S.World → S.World
erase w = record w { beliefVectors = [] }

eligibilityUnchanged : ∀ w scope → pool (erase w) scope ≡ pool w scope
eligibilityUnchanged w scope = refl

module Database (e : AP.Environment) where
  module Op = AP.Run e

  import Mimir.IndexAudit as Audit

  absentScan : ∀ w bs → Audit.Scan (Op.snapshot (erase w)) bs [] bs
  absentScan w [] = Audit.end
  absentScan w (b ∷ bs) = Audit.fix
    (missingExcludesIndex (Op.snapshot (erase w)) b (λ v ())) (absentScan w bs)

  admissibleEmpty : ∀ w r tokens v → Compatible (AP.Environment.encoder e) v →
    Op.retrievalObserved (erase w)
      (Q.vectorQuery r (retired w) (pool w (Q.Request.project r)) tokens v) (inj₂ [])
  admissibleEmpty w r tokens v valid = valid , [] , _ , absentScan w _ ,
    Perm.refl , [] , (λ pair ()) , refl , refl , refl

  reportedOmission : ∀ w r v b → Compatible (AP.Environment.encoder e) v →
    b ∈ pool w (Q.Request.project r) →
    let state = Q.vectorQuery r (retired w) (pool w (Q.Request.project r)) [] v in
    Op.retrievalObserved (erase w) state (inj₂ []) ×
    (Σ (Q.Report Belief) λ result → Op.Retrieve.advance state (inj₂ []) ≡ Q.finished result ×
      Q.Report.semanticSearch result ≡ Q.notAvailable Q.noScores × Q.Report.beliefs result ≡ []) ×
    ¬ Indexed (Op.snapshot (erase w)) b
  reportedOmission w r v b valid eligible =
    admissibleEmpty w r [] v valid , (_ , refl , refl , capEmpty (Q.Request.limit r)) ,
    missingExcludesIndex (Op.snapshot (erase w)) b (λ vector ())
```

## What would falsify the top-level claim?

Each argument below works for arbitrary histories and standards. The first
two take the store as evidence. The third and fifth distinguish an outage
from a scheduler that repeatedly has a chance to work and never succeeds.
The fourth uses independent relevance judgements. The sixth checks what the
caller was told. The final two consume measured costs. They do not infer
speed or memory use from the number of constructors in a protocol.

```agda
lostClaim : ∀ {p h} n b → b ∈ S.beliefs (db h n) → Keep (h n) (B.identity b) →
  (∀ c → c ∈ S.beliefs (db h (suc n)) → ¬ SameClaim b c) →
  ¬ ApplicationCorrectness p h
lostClaim n b present keep gone ok with Preservation.claims (A.preservation ok) n b present keep
... | c , found , same = gone c found same

falseReadiness : ∀ {p h} n b → Frame.health (h n) ≡ healthy →
  b ∈ pool (db h n) nothing → ¬ Indexed (at h n) b → ¬ ApplicationCorrectness p h
falseReadiness n b green eligible broken ok = broken (Discoverability.ready (A.discoverability ok) n green b eligible)

starvedSource : ∀ {p h} n s → Recurring h Frame.reviewAvailable →
  s ∈ L.World.sources (W.learning (db h n)) →
  (∀ k → n ≤ k → ¬ Resolved h s k) → ¬ ApplicationCorrectness p h
starvedSource n s live stored stuck ok
  with Acquisition.resolves (A.acquisition ok) live n s stored
... | k , later , done = stuck k later done

missedTarget : ∀ {p h} c → c ∈ Standard.corpus p → ∀ n a → Matches h c n a →
  ¬ Recall p c a → ¬ ApplicationCorrectness p h
missedTarget c required n a ran low ok =
  low (proj₂ (Effectiveness.quality (A.effectiveness ok) c required n a ran))

neverRepaired : ∀ {p h} n b → Recurring h Frame.embeddingAvailable →
  b ∈ pool (db h n) nothing → ¬ Indexed (at h n) b →
  (∀ k → n ≤ k → Current h b k × Snp.encoder (at h k) ≡ Snp.encoder (at h n)) →
  (∀ k → n ≤ k → ¬ Restored h b k) → ¬ ApplicationCorrectness p h
neverRepaired n b live eligible broken stable stuck ok
  with A.recovery ok live n b eligible broken stable
... | k , later , done = stuck k later done

falseCompletion : ∀ {p h} n a → a ∈ Frame.searches (h n) → Search.status a ≡ complete →
  ∀ b → b ∈ candidates (at h n) a → ¬ (B.identity b ∈ Search.scored a) →
  ¬ ApplicationCorrectness p h
falseCompletion n a ran reported b eligible omitted ok =
  omitted (proj₂ (proj₂ (proj₂ (Honest.success (A.honesty ok) n a ran reported)) b eligible))

tooSlow : ∀ {p h} n a → a ∈ Frame.searches (h n) →
  ¬ (Cost.elapsedMs (Search.cost a) ≤ Cost.elapsedMs (Standard.budget p)) →
  ¬ ApplicationCorrectness p h
tooSlow n a ran late ok = late (proj₁ (A.performance ok n a ran))

idleExceeded : ∀ {p h} n → Frame.quiescent (h n) ≡ true →
  ¬ (Frame.rssBytes (h n) ≤ Standard.idleBytes p) → ¬ ApplicationCorrectness p h
idleExceeded n quiet excess ok = excess (Resources.idle (A.resources ok) n quiet)

peakExceeded : ∀ {p h} n → ¬ (Frame.peakBytes (h n) ≤ Standard.peakBytes p) →
  ¬ ApplicationCorrectness p h
peakExceeded n excess ok = excess (proj₂ (Resources.peak (A.resources ok) n))
```
