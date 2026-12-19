# What can be written to durable memory?

The database protocol prepares a proposal. Its only durable instructions
are row edits. Insert has no old row, copy moves both cursors, erase
consumes a grant and exchange permits a storage reorder. A review insertion
also owns the writes for its candidates. There is no replace-table
instruction. In particular an upgrade can add rows and change representation
but has no grants to consume. These are local instructions on finite lists,
with no reference to the future or to a theorem about the installation.

```agda
{-# OPTIONS --safe #-}
module Mimir.Journal where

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
import Mimir.CommitAudit as C

module Rows {X : Set} (Erase : X → Set) (Copy : X → X → Set) (Insert : X → Set) where
  data Edit : List X → List X → Set where
    stop : Edit [] []
    add : ∀ {x xs ys} → Insert x → Edit xs ys → Edit xs (x ∷ ys)
    drop : ∀ {x xs ys} → Erase x → Edit xs ys → Edit (x ∷ xs) ys
    put : ∀ {x y xs ys} → Copy x y → Edit xs ys → Edit (x ∷ xs) (y ∷ ys)
    swap : ∀ {x y xs ys} → Edit xs (x ∷ y ∷ ys) → Edit xs (y ∷ x ∷ ys)

  exchange : ∀ {x y z : X} {zs} → z ∈ (x ∷ y ∷ zs) → z ∈ (y ∷ x ∷ zs)
  exchange (here e) = there (here e)
  exchange (there (here e)) = here e
  exchange (there (there m)) = there (there m)

  follow : ∀ {xs ys x} → Edit xs ys → x ∈ xs →
    Erase x ⊎ Σ X (λ y → y ∈ ys × Copy x y)
  follow (drop grant edit) (here refl) = inj₁ grant
  follow (drop grant edit) (there m) = follow edit m
  follow (put same edit) (here refl) = inj₂ (_ , here refl , same)
  follow (put same edit) (there m) with follow edit m
  ... | inj₁ grant = inj₁ grant
  ... | inj₂ (y , found , proof) = inj₂ (y , there found , proof)
  follow (add input edit) m with follow edit m
  ... | inj₁ grant = inj₁ grant
  ... | inj₂ (y , found , proof) = inj₂ (y , there found , proof)
  follow (swap edit) m with follow edit m
  ... | inj₁ grant = inj₁ grant
  ... | inj₂ (y , found , proof) = inj₂ (y , exchange found , proof)

  trace : ∀ {xs ys x} → Edit xs ys → x ∈ ys →
    Insert x ⊎ Σ X (λ y → y ∈ xs × Copy y x)
  trace (add input edit) (here refl) = inj₁ input
  trace (add input edit) (there m) = trace edit m
  trace (drop grant edit) m with trace edit m
  ... | inj₁ input = inj₁ input
  ... | inj₂ (y , found , proof) = inj₂ (y , there found , proof)
  trace (put same edit) (here refl) = inj₂ (_ , here refl , same)
  trace (put same edit) (there m) with trace edit m
  ... | inj₁ input = inj₁ input
  ... | inj₂ (y , found , proof) = inj₂ (y , there found , proof)
  trace (swap edit) m = trace edit (exchange m)

each : ∀ {X : Set} {P : X → Set} (xs : List X) → (∀ x → x ∈ xs → P x) → All P xs
each [] f = []
each (x ∷ xs) f = f x (here refl) ∷ each xs (λ y m → f y (there m))

module Plain {X : Set} (grant : X → Set) (input : X → Set) where
  open Rows grant _≡_ input public

  retained : ∀ {xs ys x} → Edit xs ys → x ∈ xs → grant x ⊎ x ∈ ys
  retained edit m with follow edit m
  ... | inj₁ g = inj₁ g
  ... | inj₂ (_ , found , refl) = inj₂ found

  inserted : ∀ {xs ys x} → Edit xs ys → x ∈ ys → x ∈ xs ⊎ input x
  inserted edit m with trace edit m
  ... | inj₁ g = inj₂ g
  ... | inj₂ (_ , found , refl) = inj₁ found
```


## Combining the relations

The same node edit governs claims and procedures. A mutable activation
score may change, but a copy of a procedure keeps its approach and its
situation. For a review, insert walks the original declarations and pairs
each with the live registry row and the concrete node in the same commit.
An acknowledgement selects a durable row, never a draft in the caller.

```agda
import Mimir.IndependentProvenance as Origin
import Mimir.LearningRecompute as Recompute

data Copy : G.Node → G.Node → Set where
  claim : ∀ {b c} → SameClaim b c → Copy (G.beliefNode b) (G.beliefNode c)
  procedure : ∀ {x y} → SameProcedure x y → Copy (G.patternNode x) (G.patternNode y)

data Emit (s : Snapshot) (i : UUID) : List LC.Candidate → Set where
  done : Emit s i []
  bind : ∀ {c cs} node →
    Registry.entry i c node false ∈ P.World.registry (L.World.publication (W.learning (Snp.store s))) →
    Realized s node c → Emit s i cs → Emit s i (c ∷ cs)

batch : ∀ {s i cs} → Emit s i cs →
  All (λ c → Σ UUID (λ node →
    Registry.entry i c node false ∈ P.World.registry (L.World.publication (W.learning (Snp.store s))) ×
    Realized s node c)) cs
batch done = []
batch (bind node entry value rest) = (node , entry , value) ∷ batch rest

nodeIn : ∀ {b ns} → b ∈ Recompute.beliefs ns → G.beliefNode b ∈ ns
nodeIn {ns = []} ()
nodeIn {ns = G.beliefNode b ∷ ns} (here refl) = here refl
nodeIn {ns = G.beliefNode b ∷ ns} (there m) = there (nodeIn m)
nodeIn {ns = G.patternNode p ∷ ns} m = there (nodeIn m)

beliefIn : ∀ {b ns} → G.beliefNode b ∈ ns → b ∈ Recompute.beliefs ns
beliefIn {ns = G.beliefNode b ∷ ns} (here refl) = here refl
beliefIn {ns = G.beliefNode b ∷ ns} (there m) = there (beliefIn m)
beliefIn {ns = G.patternNode p ∷ ns} (there m) = beliefIn m

-- Select the exact row set for one owner, rejecting duplicates even
-- when they have identical bytes. The same atomic insertion rule serves
-- explicit insertions and review-generated beliefs.
open import Mimir.UUIDGroups using (_≟UUID_)
open import Relation.Nullary using (yes; no)

owned : UUID → List (UUID × S.Vector) → List S.Vector
owned i [] = []
owned i ((j , v) ∷ xs) with i ≟UUID j
... | yes _ = v ∷ owned i xs
... | no _ = owned i xs

project : ∀ {i v xs} → (i , v) ∈ xs → v ∈ owned i xs
project {i} {xs = (j , w) ∷ xs} m with i ≟UUID j
... | yes _ with m
...   | here refl = here refl
...   | there found = there (project found)
project {i} {xs = (j , w) ∷ xs} (here refl) | no diff = ⊥-elim (diff refl)
project {i} {xs = (j , w) ∷ xs} (there m) | no diff = project m

embed : ∀ {i v} xs → v ∈ owned i xs → (i , v) ∈ xs
embed [] ()
embed {i} ((j , w) ∷ xs) m with i ≟UUID j
... | no _ = there (embed xs m)
... | yes refl with m
...   | here refl = here refl
...   | there later = there (embed xs later)

one : ∀ {X : Set} {x y : X} → x ∈ (y ∷ []) → x ≡ y
one (here eq) = eq

receipt : Snapshot → Belief → S.Vector → Receipt
receipt s b v = record { owner = B.identity b ; input = B.content b
                       ; model = Snp.encoder s ; output = v }

data Create (s : Snapshot) : G.Node → Set where
  procedureRow : ∀ x → Create s (G.patternNode x)
  beliefRow : ∀ b v → receipt s b v ∈ Snp.receipts s →
    Compatible (Snp.encoder s) v →
    owned (B.identity b) (W.beliefVectors (Snp.store s)) ≡ v ∷ [] →
    Create s (G.beliefNode b)

insertedIndex : ∀ {s b} → Create s (G.beliefNode b) → Indexed s b
insertedIndex {s} (beliefRow b v observed usable exact) = record
  { evidence = receipt s b v ; witnessed = observed ; owns = refl ; current = refl ; matches = refl
  ; usable = usable ; stored = embed _ (subst (v ∈_) (sym exact) (here refl))
  ; unique = λ w m → one (subst (w ∈_) exact (project m)) }

module Write (f : Frame) (s : Snapshot) where
  old = Snp.store (Frame.snapshot f)
  new = Snp.store s
  module Nodes = Rows (λ x → C.Release f (G.nodeID x)) Copy (Create s)
  module Inputs = Plain (λ x → C.Release f (owner x)) (λ _ → ⊤)
  module Origins = Plain {UUID × Origin.Stored} (λ x → C.Release f (proj₁ x)) (λ _ → ⊤)
  module Grounds = Plain (λ x → C.Release f (S.Ground.belief x) ⊎ x ∈ Frame.withdrawn f) (λ _ → ⊤)
  module Links = Plain (λ x → C.Release f (E.Edge.from x) ⊎ C.Release f (E.Edge.to x) ⊎
    x ∈ Frame.unlinked f) (λ _ → ⊤)
  module HistoryOf (i : UUID) = Plain (λ _ → C.Release f i)
    (λ v → Emit s i (V.Review.candidates (J.Version.requested v)))

  record Program : Set where
    field
      nodes : Nodes.Edit (S.nodes old) (S.nodes new)
      sources : Inputs.Edit (C.sources old) (C.sources new)
      origins : Origins.Edit (L.World.independentOrigins (W.learning old))
        (L.World.independentOrigins (W.learning new))
      grounds : Grounds.Edit (W.grounds old) (W.grounds new)
      links : Links.Edit (S.edges old) (S.edges new)
      reviews : ∀ i → HistoryOf.Edit i (C.versions old i) (C.versions new i)

  module Run (script : Program) where
    open Program script
    newIndexed : ∀ b → b ∈ S.beliefs new →
      (∀ oldBelief → oldBelief ∈ S.beliefs old → B.identity oldBelief ≢ B.identity b) →
      Indexed s b
    newIndexed b found fresh with Nodes.trace nodes (nodeIn found)
    ... | inj₁ create = insertedIndex create
    ... | inj₂ (_ , m , claim (same , _)) = ⊥-elim (fresh _ (beliefIn m) same)

    belief : ∀ b → b ∈ S.beliefs old → C.Release f (B.identity b) ⊎
      Σ Belief (λ c → c ∈ S.beliefs new × SameClaim b c)
    belief b m with Nodes.follow nodes (nodeIn m)
    ... | inj₁ grant = inj₁ grant
    ... | inj₂ (_ , found , claim same) = inj₂ (_ , beliefIn found , same)

    patternRow : ∀ x → G.patternNode x ∈ S.nodes old → C.Release f (T.identity x) ⊎
      Σ G.PatternValues (λ y → G.patternNode y ∈ S.nodes new × SameProcedure x y)
    patternRow x m with Nodes.follow nodes m
    ... | inj₁ grant = inj₁ grant
    ... | inj₂ (_ , found , procedure same) = inj₂ (_ , found , same)

    support : ∀ x → x ∈ W.grounds old → C.Release f (S.Ground.belief x) ⊎
      x ∈ Frame.withdrawn f ⊎ x ∈ W.grounds new
    support x m with Grounds.retained grounds m
    ... | inj₁ (inj₁ a) = inj₁ a
    ... | inj₁ (inj₂ b) = inj₂ (inj₁ b)
    ... | inj₂ kept = inj₂ (inj₂ kept)

    edge : ∀ x → x ∈ S.edges old → C.Release f (E.Edge.from x) ⊎
      C.Release f (E.Edge.to x) ⊎ x ∈ Frame.unlinked f ⊎ x ∈ S.edges new
    edge x m with Links.retained links m
    ... | inj₁ (inj₁ a) = inj₁ a
    ... | inj₁ (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
    ... | inj₁ (inj₂ (inj₂ c)) = inj₂ (inj₂ (inj₁ c))
    ... | inj₂ kept = inj₂ (inj₂ (inj₂ kept))

    delta : C.Delta f s
    delta = record
      { beliefs = each _ belief
      ; procedures = each _ λ node m x eq → patternRow x (subst (_∈ S.nodes old) eq m)
      ; origins = each _ λ x → Origins.retained origins
      ; support = each _ support ; edges = each _ edge
      ; history = λ i → each _ λ v → HistoryOf.retained i (reviews i)
      ; inputs = each _ λ x → Inputs.retained sources }

    published : ∀ i v → v ∈ C.versions new i → ¬ (v ∈ C.versions old i) → C.Batch s i v
    published i v m fresh = batch (C.unless (HistoryOf.inserted i (reviews i) m) fresh)
```
