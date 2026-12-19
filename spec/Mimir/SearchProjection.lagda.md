# Which fields does exact search need?

A search for five lessons used to fetch every timestamp, confidence and
prior parameter before discarding almost all of them. Keep the exact
identity, text, scope, memory class and current probability in a projection
in source order. A normalized lexical key must represent the same whole
text under the selected Unicode rules. Keep the original input binding for
receipts. Precision, order and duplicate occurrences matter even before a
limit of one. Two tied claims can otherwise swap at the page boundary.

Here a compact record is embedded in the reference type by erasing the
unused fields. These zeros are mathematical placeholders. They are never
returned to a caller. Fetch the actual selected records by identity in
the same snapshot, in the order computed below. A content or probability
change replaces its projected row in the same transaction. A partial
write rolls back both sides. Resuming a read across a snapshot change
requires starting over, including eligibility and cost accounting.

```agda
{-# OPTIONS --safe #-}
module Mimir.SearchProjection where

open import Mimir.Purpose
open import Data.Integer using (+_)
open import Data.Bool using (Bool; true; false; not)
open import Data.Float.Base using (_<ᵇ_)
open import Data.List using (List; []; _∷_; map; filterᵇ; _++_; take; concatMap)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≟_)
open import Data.Product using (_×_; _,_; proj₂)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)
open import Mimir.Text using (Text; isWhitespace)
import Mimir.RetrievalRanking as R

thin : Belief → Belief
thin b = record b { created = + 0 ; activated = + 0
  ; confidence = 0.0 ; alpha = 0.0 ; beta = 0.0 ; alpha0 = 0.0 ; beta0 = 0.0 }

module Stable {A : Set} (f : A → A) (cmp : A → A → Bool)
              (same : ∀ x y → cmp (f x) (f y) ≡ cmp x y) where
  place : ∀ x xs → R.insert cmp (f x) (map f xs) ≡ map f (R.insert cmp x xs)
  place x [] = refl
  place x (y ∷ ys) rewrite same x y with cmp x y
  ... | true = refl
  ... | false = cong (f y ∷_) (place x ys)

  ordered : ∀ xs → R.sort cmp (map f xs) ≡ map f (R.sort cmp xs)
  ordered [] = refl
  ordered (x ∷ xs) rewrite ordered xs = place x (R.sort cmp xs)

select : ∀ {A : Set} (f : A → A) (test : A → Bool) →
  (∀ x → test (f x) ≡ test x) → ∀ xs →
  filterᵇ test (map f xs) ≡ map f (filterᵇ test xs)
select f test ok [] = refl
select f test ok (x ∷ xs) rewrite ok x with test x
... | true = cong (f x ∷_) (select f test ok xs)
... | false = select f test ok xs

owners : ∀ xs → ids (map thin xs) ≡ ids xs
owners [] = refl
owners (b ∷ bs) = cong (B.identity b ∷_) (owners bs)

eligible : ∀ scope retiredIds bs →
  filterᵇ (R.eligible scope retiredIds) (map thin bs) ≡
  map thin (filterᵇ (R.eligible scope retiredIds) bs)
eligible scope retiredIds = select thin (R.eligible scope retiredIds) (λ _ → refl)

prior : ∀ xs → R.priorRanking (map thin xs) ≡ R.priorRanking xs
prior xs rewrite Stable.ordered thin (λ b c → not (B.probability b <ᵇ B.probability c))
  (λ _ _ → refl) xs = owners _

append : ∀ {A C : Set} (f : A → C) xs ys →
  map f xs ++ map f ys ≡ map f (xs ++ ys)
append f [] ys = refl
append f (x ∷ xs) ys = cong (f x ∷_) (append f xs ys)

preferred : ∀ pref xs → R.typeRanking pref (map thin xs) ≡ R.typeRanking pref xs
preferred nothing xs = refl
preferred (just wanted) xs = trans (cong ids
  (trans (cong₂ _++_ (select thin yesType (λ _ → refl) xs)
                     (select thin other (λ _ → refl) xs))
    (append thin (filterᵇ yesType xs) (filterᵇ other xs))))
  (owners (filterᵇ yesType xs ++ filterᵇ other xs))
  where
  yesType = λ b → R.sameMemory wanted (B.memory b)
  other = λ b → not (yesType b)

pair : ℕ × Belief → ℕ × Belief
pair (n , b) = n , thin b

compare : ∀ x y → R.tokenBefore (pair x) (pair y) ≡ R.tokenBefore x y
compare (n , b) (m , c) with n ≟ m
... | yes _ = refl
... | no _ = refl

lexical : ∀ u q xs → R.tokenRanking u q (map thin xs) ≡ R.tokenRanking u q xs
lexical u q xs = trans (cong (λ ps → map key (R.sort R.tokenBefore (filterᵇ keep ps))) (counts xs))
  (trans (cong (λ ps → map key (R.sort R.tokenBefore ps)) (select pair keep (λ _ → refl) raw))
  (trans (cong (map key) (Stable.ordered pair R.tokenBefore compare kept))
         (sameKeys (R.sort R.tokenBefore kept))))
  where
  score = λ b → R.hits (R.split isWhitespace (R.Unicode.lowercase u q))
    (R.Unicode.lowercase u (B.content b)) , b
  keep : ℕ × Belief → Bool
  keep (n , _) = not (does (n ≟ 0))
  key = λ (z : ℕ × Belief) → B.identity (proj₂ z)
  raw = map score xs
  kept = filterᵇ keep raw
  counts : ∀ ys → map score (map thin ys) ≡ map pair (map score ys)
  counts [] = refl
  counts (b ∷ bs) = cong (score (thin b) ∷_) (counts bs)
  sameKeys : ∀ ys → map key (map pair ys) ≡ map key ys
  sameKeys [] = refl
  sameKeys (x ∷ ys) = cong (key x ∷_) (sameKeys ys)

prefix : ∀ n xs → R.cap n (map thin xs) ≡ map thin (R.cap n xs)
prefix nothing xs = refl
prefix (just zero) xs = refl
prefix (just (suc n)) [] = refl
prefix (just (suc n)) (b ∷ bs) = cong (thin b ∷_) (prefix (just n) bs)

fusion : ∀ vs ts pref n xs →
  ids (R.Fusion.rank vs ts pref n (map thin xs)) ≡ ids (R.Fusion.rank vs ts pref n xs)
fusion vs ts pref n xs rewrite prior xs | preferred pref xs
  | Stable.ordered thin (λ b c → not (R.Fusion.get (B.identity b)
      (R.Fusion.scores vs ts (R.priorRanking xs) (R.typeRanking pref xs)) <ᵇ
      R.Fusion.get (B.identity c) (R.Fusion.scores vs ts (R.priorRanking xs) (R.typeRanking pref xs))))
      (λ _ _ → refl) xs = trans (cong ids (prefix n _)) (owners _)
```

## Who can remove a supersession?

Store each active review's contribution in its own slot, keyed by the
experience and its active source and review revisions. A correction
replaces that slot. A withdrawal removes it. If two reviews retire the
same claim, deleting either leaves the other contribution intact. A
single mutable 'retired' bit cannot express that distinction. The list
below is the ordered contents of the index, not a requirement to read
historical JSON or reconstruct a list for each query.

The same edit algebra works for projected claims. Retaining an unchanged
row advances both cursors. Replacement is deletion followed by insertion.
The indices of the edit describe the old and new authoritative sequences.
Thus an edit that skips an actual change has the wrong type. An aborted
commit keeps the previous sequence. Rebuilding every slot is a valid
initialization or recovery path. Normal operation updates changed slots
inside the transaction that changes their sources.

```agda
import Mimir.ReviewSchema as V
import Mimir.ApplicationStore as S
import Mimir.LearningRecompute as C
import Mimir.LearningStore as L
open import Data.List using (concat)

data Edit {A : Set} : List A → List A → Set where
  done : Edit [] []
  keep : ∀ {x xs ys} → Edit xs ys → Edit (x ∷ xs) (x ∷ ys)
  remove : ∀ {x xs ys} → Edit xs ys → Edit (x ∷ xs) ys
  add : ∀ {xs ys} x → Edit xs ys → Edit xs (x ∷ ys)

patch : ∀ {A C : Set} {xs ys} (f : A → C) → Edit xs ys → List C → List C
patch f done _ = []
patch f (keep e) (c ∷ cs) = c ∷ patch f e cs
patch f (keep e) [] = []
patch f (remove e) (_ ∷ cs) = patch f e cs
patch f (remove e) [] = []
patch f (add x e) cs = f x ∷ patch f e cs

maintained : ∀ {A C : Set} {xs ys} (f : A → C) (e : Edit xs ys) →
  patch f e (map f xs) ≡ map f ys
maintained f done = refl
maintained f (keep {x} e) = cong (f x ∷_) (maintained f e)
maintained f (remove e) = maintained f e
maintained f (add x e) = cong (f x ∷_) (maintained f e)

active : S.World → List V.Review
active w = C.activeReviewsScoped nothing (L.identities (W.learning w)) (ledger w)

contributions : ∀ rs → concat (map V.Review.superseded rs) ≡ concatMap V.Review.superseded rs
contributions [] = refl
contributions (r ∷ rs) = cong (V.Review.superseded r ++_) (contributions rs)

updated : ∀ w w′ (reviews : Edit (active w) (active w′))
  (claims : Edit (S.beliefs w) (S.beliefs w′)) scope →
  filterᵇ (R.eligible scope (concat (patch V.Review.superseded reviews
    (map V.Review.superseded (active w)))))
    (patch thin claims (map thin (S.beliefs w))) ≡ map thin (pool w′ scope)
updated w w′ reviews claims scope rewrite maintained V.Review.superseded reviews
  | maintained thin claims | contributions (active w′) = eligible scope (retired w′) (S.beliefs w′)
```

## When can the next search skip hashing?

Replacing an embedding with another vector of the same dimension can
leave a stale validation flag. Every writer, including an old client,
must pass the same write barrier. Either publish matching evidence
atomically or invalidate the previous certification. A restore that
cannot preserve this invariant starts unverified. No grace interval
for an unverified row is allowed. A background scrub may find problems
early but cannot authorize use. If external storage cannot attest to
unchanged bytes, synchronously check the exact input and output again.

For example, changing a probability affects ordering but leaves text
and vectors alone. Reuse the old proof when its evidence still exists,
its owner and text are unchanged, the encoder matches, and the complete
relation of outputs for that owner has not changed. Requiring equality
of the whole store would invalidate unrelated owners on every insert.
Checking only revision numbers would permit untouched metadata to hide
a replaced output. The storage boundary must enforce the conditions
below or pay for verification. No proof of a digest algorithm is needed.

```agda
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (subst)
import Mimir.IndexAudit as I

record Unchanged {s : Snapshot} {b : Belief} (proof : Indexed s b)
                 (t : Snapshot) (c : Belief) : Set where
  field
    ownerEq : B.identity b ≡ B.identity c
    text : B.content b ≡ B.content c
    encoder : Snp.encoder s ≡ Snp.encoder t
    retained : Indexed.evidence proof ∈ Snp.receipts t
    forward : ∀ v → (B.identity b , v) ∈ W.beliefVectors (Snp.store s) →
      (B.identity c , v) ∈ W.beliefVectors (Snp.store t)
    backward : ∀ v → (B.identity c , v) ∈ W.beliefVectors (Snp.store t) →
      (B.identity b , v) ∈ W.beliefVectors (Snp.store s)

  carry : Indexed t c
  carry = record
    { evidence = Indexed.evidence proof ; witnessed = retained
    ; owns = trans (Indexed.owns proof) ownerEq ; current = trans (Indexed.current proof) text
    ; matches = trans (Indexed.matches proof) encoder
    ; usable = subst (λ m → Compatible m (Receipt.output (Indexed.evidence proof)))
        encoder (Indexed.usable proof)
    ; stored = forward _ (Indexed.stored proof)
    ; unique = λ v found → Indexed.unique proof v (backward v found) }

-- A write that leaves an old receipt in place but changes the vector
-- cannot reuse the certificate, even when the owner and text still match.
replacement : ∀ {s b t c} (old : Indexed s b) v →
  (B.identity c , v) ∈ W.beliefVectors (Snp.store t) →
  ¬ (v ≡ Receipt.output (Indexed.evidence old)) → ¬ Unchanged old t c
replacement old v present differs unchanged =
  differs (Indexed.unique (Unchanged.carry unchanged) v present)

data State (s : Snapshot) (b : Belief) : Set where
  missing preparing stale damaged : ¬ Indexed s b → State s b
  current : Indexed s b → State s b
  unchecked : State s b

verify : ∀ {s b} → State s b → (Indexed s b ⊎ ¬ Indexed s b) → Indexed s b ⊎ ¬ Indexed s b
verify (current ok) _ = inj₁ ok
verify (missing gap) _ = inj₂ gap
verify (preparing gap) _ = inj₂ gap
verify (stale gap) _ = inj₂ gap
verify (damaged gap) _ = inj₂ gap
verify unchecked result = result

-- Any two legal ways of obtaining evidence, including the incremental
-- path and a complete synchronous audit, have the same ordered partition.
agree : ∀ {s bs xs ys us vs} → I.Scan s bs xs ys → I.Scan s bs us vs →
  xs ≡ us × ys ≡ vs
agree I.end I.end = refl , refl
agree (I.use ok a) (I.fix gap b) = ⊥-elim (gap ok)
agree (I.fix gap a) (I.use ok b) = ⊥-elim (gap ok)
agree (I.use ok a) (I.use other b) with agree a b
... | refl , refl = refl , refl
agree (I.fix gap a) (I.fix other b) with agree a b
... | refl , refl = refl , refl
```

## How much work belongs to a project query?

A project with 238 visible rows once caused 16,088 passes over that list.
Establish scope once, including global rows, before consulting any
vector. Each visible identity is visited once. Missing or stale entries
contribute to the repair list and never to the distance order. A physical
hash join or an indexed lookup may realize these visits. The contract
counts owner checks, independent of database plan spelling. Never expand
the project list once per vector in the database. A single streaming
pass over all identities costs more than an indexed point lookup but
avoids multiplying the two populations.

```agda
open import Mimir.UUIDGroups using (UUID)
open import Data.List using (length)

scopeRows : S.World → Data.Maybe.Maybe Text → List Belief
scopeRows w scope = filterᵇ (R.eligible scope (retired w)) (map thin (S.beliefs w))

visits : ∀ {s bs good bad} → I.Scan s bs good bad → List UUID
visits I.end = []
visits (I.use {b} _ tail) = B.identity b ∷ visits tail
visits (I.fix {b} _ tail) = B.identity b ∷ visits tail

onePass : ∀ {s bs good bad} (pass : I.Scan s bs good bad) →
  visits pass ≡ ids bs
onePass I.end = refl
onePass (I.use {b} _ tail) = cong (B.identity b ∷_) (onePass tail)
onePass (I.fix {b} _ tail) = cong (B.identity b ∷_) (onePass tail)

record Transaction (w w′ : S.World) : Set where
  field
    reviews : Edit (active w) (active w′)
    claims : Edit (S.beliefs w) (S.beliefs w′)
  visible = λ scope → filterᵇ (R.eligible scope (concat (patch V.Review.superseded reviews
    (map V.Review.superseded (active w)))))
    (patch thin claims (map thin (S.beliefs w)))
  coherent : ∀ scope → visible scope ≡ scopeRows w′ scope
  coherent scope = trans (updated w w′ reviews claims scope)
    (sym (eligible scope (retired w′) (S.beliefs w′)))
```
