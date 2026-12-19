# What can a commit remove?

Before committing, walk the old relations against the proposed database.
An item has a successor or an explicit release from the initiating request.
For example, unlinking one edge does not permit deletion of either endpoint.
A migration has no releases. An aborted transaction and a stopped installation
compare the same durable state to itself. Compare values even when keys match.
Counts would accept silently replacing one project with another.

The lists of permissions are independent inputs fixed before checking the
write. The application protocol still determines whether a request is
authorized. This second check also applies to startup and migration, which
do not enter through an ordinary tool request.

```agda
{-# OPTIONS --safe #-}
module Mimir.CommitAudit where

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

get : ∀ {A : Set} {P : A → Set} {xs x} → All P xs → x ∈ xs → P x
get (p ∷ ps) (here refl) = p
get (p ∷ ps) (there later) = get ps later

Release : Frame → UUID → Set
Release f i = i ∈ Frame.removed f ⊎ i ∈ Frame.replaced f

retain : ∀ {f i} {X : Set} → Release f i ⊎ X → Keep f i → X
retain (inj₁ (inj₁ gone)) (stay , _) = ⊥-elim (stay gone)
retain (inj₁ (inj₂ edited)) (_ , fixed) = ⊥-elim (fixed edited)
retain (inj₂ kept) _ = kept

unless : ∀ {X Y : Set} → X ⊎ Y → ¬ X → Y
unless (inj₁ x) no = ⊥-elim (no x)
unless (inj₂ y) no = y

sources : S.World → List L.SourceVersion
sources w = L.World.sources (W.learning w)

versions : S.World → UUID → List J.Version
versions w = J.World.histories (ledger w)

record Delta (f : Frame) (next : Snapshot) : Set where
  old = Snp.store (Frame.snapshot f)
  new = Snp.store next
  field
    beliefs : All (λ b → Release f (B.identity b) ⊎
      Σ Belief (λ c → c ∈ S.beliefs new × SameClaim b c)) (S.beliefs old)
    procedures : All (λ node → ∀ x → node ≡ G.patternNode x → Release f (T.identity x) ⊎
      Σ G.PatternValues (λ y → G.patternNode y ∈ S.nodes new × SameProcedure x y)) (S.nodes old)
    origins : All (λ pair → Release f (proj₁ pair) ⊎
      pair ∈ L.World.independentOrigins (W.learning new)) (L.World.independentOrigins (W.learning old))
    support : All (λ g → Release f (S.Ground.belief g) ⊎
      g ∈ Frame.withdrawn f ⊎ g ∈ W.grounds new) (W.grounds old)
    edges : All (λ e → Release f (E.Edge.from e) ⊎ Release f (E.Edge.to e) ⊎
      e ∈ Frame.unlinked f ⊎ e ∈ S.edges new) (S.edges old)
    history : ∀ i → All (λ v → Release f i ⊎ v ∈ versions new i) (versions old i)
    inputs : All (λ s → Release f (owner s) ⊎ s ∈ sources new) (sources old)

preserves : ∀ h → (∀ n → Delta (h n) (at h (suc n))) → Preservation h
Preservation.claims (preserves h d) n b m k = retain {f = h n} (get (Delta.beliefs (d n)) m) k
Preservation.procedures (preserves h d) n x m k = retain {f = h n} (get (Delta.procedures (d n)) m x refl) k
Preservation.origins (preserves h d) n pair m k = retain {f = h n} (get (Delta.origins (d n)) m) k
Preservation.support (preserves h d) n g m k = unless (retain {f = h n} (get (Delta.support (d n)) m) k)
Preservation.links (preserves h d) n e m a b = unless (retain {f = h n} (retain {f = h n} (get (Delta.edges (d n)) m) a) b)
Preservation.reviews (preserves h d) n i v m k = retain {f = h n} (get (Delta.history (d n) i) m) k
Preservation.sources (preserves h d) n s m k = retain {f = h n} (get (Delta.inputs (d n)) m) k
```

## Can a repair make another belief disappear from search?

Check the difference between consecutive backlogs. Each outstanding item
under an unchanged encoder must already be in the old backlog, or have no
matching predecessor in the old pool. This permits a newly eligible belief
and rejects a repair which simply moves a hole to a different owner. Use
the same partition for all three checks, including a complete scan at
startup. A model change can invalidate the whole collection.

```agda
record Continuity (h : History) (n : ℕ) (before : I.Patrol h n)
                  (after : I.Patrol h (suc n)) : Set where
  field
    explain : Snp.encoder (at h n) ≡ Snp.encoder (at h (suc n)) →
      All (λ c → ∀ b → b ∈ pool (db h n) nothing → SameClaim b c →
        b ∈ I.Patrol.backlog before) (I.Patrol.backlog after)

discover : ∀ h (observe : ∀ n → I.Patrol h n) →
  (∀ n → Continuity h n (observe n) (observe (suc n))) → Discoverability h
Discoverability.ready (discover h observe links) n green =
  proj₂ (proj₂ (I.Patrol.ready (observe n) green))
Discoverability.retains (discover h observe links) n b c past ok now same model =
  classify (I.Patrol.inspected (observe (suc n))) now
    (λ gap → proj₂ (I.reason (I.Patrol.inspected (observe n))
      (get (Continuity.explain (links n) model) gap b past same)) ok)
  where
  classify : ∀ {bs good bad} → I.Scan (at h (suc n)) bs good bad → c ∈ bs →
    ¬ (c ∈ bad) → Indexed (at h (suc n)) c
  classify (I.use row rest) (here refl) no = row
  classify (I.use row rest) (there later) no = classify rest later no
  classify (I.fix gap rest) (here refl) no = ⊥-elim (no (here refl))
  classify (I.fix gap rest) (there later) no = classify rest later (λ x → no (there x))
```

## Who owns the result of a review?

Walk the new ledger too. Existing rows are replay evidence. Every other
row needs a batch covering the original declarations, including declarations
that disappear during materialization. Look for an active registry entry
with that exact source and declaration. A belief needs a usable receipt at
the same commit. Reusing an old candidate without a vector therefore calls
for repair before that commit. This deliberately checks reused identities
as well as newly allocated ones. Acknowledgement follows durable recording.
Backlog reconstruction uses all stored source revisions, including those
accepted before an upgrade.

```agda
Batch : Snapshot → UUID → J.Version → Set
Batch s i v = All (λ c → Σ UUID (λ node →
  Registry.entry i c node false ∈ P.World.registry (L.World.publication (W.learning (Snp.store s))) ×
  Realized s node c)) (V.Review.candidates (J.Version.requested v))

record Intake (h : History) (n : ℕ) : Set where
  field
    acknowledgements : All (λ s → s ∈ sources (db h n)) (Frame.accepted (h n))
    outstanding : All (λ s → Jobs.ReviewSlot h s n) (sources (db h n))
    ledgerCheck : ∀ i → All (λ v → v ∈ versions (db h n) i ⊎ Batch (at h (suc n)) i v)
      (versions (db h (suc n)) i)

acquire : ∀ h → (∀ n → Intake h n) → Acquisition h
Acquisition.durable (acquire h accept) n s m = get (Intake.acknowledgements (accept n)) m
Acquisition.resolves (acquire h accept) live n s m =
  Jobs.Dispatch.Run.settles h Frame.reviewAvailable (Resolved h s)
    (get (Intake.outstanding (accept n)) m) live
Acquisition.publishes (acquire h accept) n i v m fresh c declared
  with get (unless (get (Intake.ledgerCheck (accept n) i) m) fresh) declared
... | node , active , material =
  Registry.entry i c node false , active , refl , refl , refl , material
```
