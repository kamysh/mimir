# When does Mimir fulfil its purpose?

If yesterday's knowledge disappears from tomorrow's search, accepting today's
request proves very little. The unit of observation here is the life of an
installation. A history starts **before** a supported upgrade and continues
through shutdown, restart, repair, and later use. A stopped process contributes
unchanged observations while it is down. Every index is a logical observation,
including the initial state and each durable commit. The independent observer
records a query at its final read snapshot, with the outcome and total cost of
that request. The measured peak covers the entire interval between observations.

These are obligations on **all** admitted executions, including failures. They
are not extra guards that may discard inconvenient executions. A release must
also exhibit the required successful executions. The comparison with today's
model is in [the verification chapter](PurposeEvidence.lagda.md).

```agda
{-# OPTIONS --safe #-}
module Mimir.Purpose where

open import Data.Integer using (+_)
import Mimir.LearningCandidates as LC
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _+_; _*_)
open import Data.List using (List; []; _∷_; length; map; concatMap; filterᵇ; take)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym)
open import Mimir.UUIDGroups using (UUID)
open import Mimir.Text using (Text; nonblank)
import Mimir.ApplicationStore as S
import Mimir.CandidateGraph as G
import Mimir.LearningStore as L
import Mimir.LearningRecompute as C
import Mimir.ReviewPreparationPublication as P
import Mimir.ReviewSchema as V
import Mimir.ReviewLedger as J
import Mimir.ExperienceSchema as X
import Mimir.ReviewEdges as E
import Mimir.CandidateRegistry as Registry
import Mimir.RetrievalRanking as R
import Mimir.RetrievalProtocol as Q
import Mimir.DocumentQuery as D

Belief = G.BeliefValues
module B = G.BeliefValues
module W = S.World
module SV = L.SourceVersion

ledger : S.World → J.World
ledger w = P.World.ledger (L.World.publication (W.learning w))

retired : S.World → List UUID
retired w = concatMap V.Review.superseded
  (C.activeReviewsScoped nothing (L.identities (W.learning w)) (ledger w))

pool : S.World → Maybe Text → List Belief
pool w scope = filterᵇ (R.eligible scope (retired w)) (S.beliefs w)

ids : List Belief → List UUID
ids = map B.identity

record Model : Set where
  field revision : Text
        dimension : ℕ
        named : nonblank revision ≡ true
        positive : 0 < dimension

record Receipt : Set where
  field owner : UUID
        input : Text
        model : Model
        output : S.Vector

record Snapshot : Set where
  field store : S.World
        encoder : Model
        receipts : List Receipt

module Snp = Snapshot

record Cost : Set where
  field elapsedMs roundTrips bytesRead rowsDecoded : ℕ

data Status : Set where
  complete degraded unavailable empty unknown : Status

record Search : Set where
  field request : Q.Request
        queryReceipt : Maybe Receipt
        scored : List UUID
        returned : List UUID
        status : Status
        cost : Cost

data Health : Set where
  healthy impaired unverified : Health

record Frame : Set where
  field snapshot : Snapshot
        searches : List Search
        health : Health
        -- Independently authorized changes for the transition to the next frame.
        removed replaced : List UUID
        unlinked : List E.Edge
        withdrawn : List S.Ground
        accepted : List L.SourceVersion
        -- Successful external opportunities, not decisions to schedule work.
        reviewAvailable embeddingAvailable running : Bool
        quiescent : Bool
        rssBytes peakBytes : ℕ

History = ℕ → Frame

at : History → ℕ → Snapshot
at h n = Frame.snapshot (h n)

db : History → ℕ → S.World
db h n = Snp.store (at h n)
```

## 1. Knowledge preservation

Changing a confidence score is normal. Changing the original statement,
its project, or its creation time changes what was learned. Preserve these
along with the identity and memory type. Keep independent provenance,
the review record and the support for a surviving claim, including its
incident relationships. Explicit replacement can change support.
An independent unlink or withdrawal releases only that particular relation.
Procedures retain their situation and approach even as their counters change. Removing
the opposite endpoint can remove an edge. An upgrade or crash grants no
authority. The authorization lists must come from the accepted operation,
including authorized expiry or project deletion, never from a diff of what
disappeared. Checking each adjacent pair catches a transient loss even if
a later restore masks it.

```agda
SameClaim : Belief → Belief → Set
SameClaim b c = B.identity b ≡ B.identity c × B.content b ≡ B.content c ×
  B.project b ≡ B.project c × B.memory b ≡ B.memory c × B.created b ≡ B.created c

Keep : Frame → UUID → Set
Keep f i = ¬ (i ∈ Frame.removed f) × ¬ (i ∈ Frame.replaced f)

module T = G.PatternValues

SameProcedure : G.PatternValues → G.PatternValues → Set
SameProcedure x y = T.identity x ≡ T.identity y × T.situation x ≡ T.situation y ×
  T.approach x ≡ T.approach y × T.project x ≡ T.project y × T.created x ≡ T.created y

record Preservation (h : History) : Set where
  field
    claims : ∀ n b → b ∈ S.beliefs (db h n) → Keep (h n) (B.identity b) →
      Σ Belief (λ c → c ∈ S.beliefs (db h (suc n)) × SameClaim b c)
    procedures : ∀ n x → G.patternNode x ∈ S.nodes (db h n) → Keep (h n) (T.identity x) →
      Σ G.PatternValues (λ y → G.patternNode y ∈ S.nodes (db h (suc n)) × SameProcedure x y)
    origins : ∀ n pair → pair ∈ L.World.independentOrigins (W.learning (db h n)) →
      Keep (h n) (proj₁ pair) →
      pair ∈ L.World.independentOrigins (W.learning (db h (suc n)))
    support : ∀ n g → g ∈ W.grounds (db h n) → Keep (h n) (S.Ground.belief g) →
      ¬ (g ∈ Frame.withdrawn (h n)) → g ∈ W.grounds (db h (suc n))
    links : ∀ n e → e ∈ S.edges (db h n) → Keep (h n) (E.Edge.from e) →
      Keep (h n) (E.Edge.to e) → ¬ (e ∈ Frame.unlinked (h n)) →
      e ∈ S.edges (db h (suc n))
    reviews : ∀ n i v → v ∈ J.World.histories (ledger (db h n)) i →
      Keep (h n) i → v ∈ J.World.histories (ledger (db h (suc n))) i
    sources : ∀ n s → s ∈ L.World.sources (W.learning (db h n)) →
      Keep (h n) (X.Experience.identity (SV.payload s)) →
      s ∈ L.World.sources (W.learning (db h (suc n)))
```

## 2. Semantic discoverability

A vector may be present yet encode an older text. Two models can also share
a dimension. Require an external inference receipt tied to the exact owner,
text, encoder revision and stored bytes. The physical representation of this
evidence is a refinement obligation. Merely relabelling old vectors with the
current revision is insufficient. Use the existing numerical admission rule
and reject ambiguous rows. Unscoped eligibility includes global knowledge
and excludes working and superseded records even when no search is running.
Once indexed, unchanged eligible knowledge stays indexed under the same
encoder. Otherwise a repair could move the gap from one belief to another
forever. A change of model requires fresh evidence for the new model.

```agda
Compatible : Model → S.Vector → Set
Compatible m v = length v ≡ Model.dimension m × D.usableVector v ≡ true

record Indexed (s : Snapshot) (b : Belief) : Set where
  field
    evidence : Receipt
    witnessed : evidence ∈ Snp.receipts s
    owns : Receipt.owner evidence ≡ B.identity b
    current : Receipt.input evidence ≡ B.content b
    matches : Receipt.model evidence ≡ Snp.encoder s
    usable : Compatible (Snp.encoder s) (Receipt.output evidence)
    stored : (B.identity b , Receipt.output evidence) ∈ W.beliefVectors (Snp.store s)
    unique : ∀ v → (B.identity b , v) ∈ W.beliefVectors (Snp.store s) →
      v ≡ Receipt.output evidence

Covered : Snapshot → Maybe Text → Set
Covered s scope = ∀ b → b ∈ pool (Snp.store s) scope → Indexed s b

record Discoverability (h : History) : Set where
  field
    ready : ∀ n → Frame.health (h n) ≡ healthy → Covered (at h n) nothing
    retains : ∀ n b c → b ∈ pool (db h n) nothing → Indexed (at h n) b →
      c ∈ pool (db h (suc n)) nothing → SameClaim b c →
      Snp.encoder (at h n) ≡ Snp.encoder (at h (suc n)) → Indexed (at h (suc n)) c
```

## 3. Acquisition completeness

Consider a review that arrives just after a correction. Its answer cannot
discharge the corrected revision. Every accepted revision must be durable,
then receive a valid applied review for that source, be overtaken by an
actual newer revision, or be explicitly withdrawn. When a review enters the ledger, each requested candidate must already
have a live registry entry and a matching node in that commit. Check the
request because materialization can consume declarations. A newly learned
belief must be indexed immediately. Historical omissions remain subject to
recovery. A reasoned review may
yield no new belief. A boolean “processed” flag is insufficient. A stopped
judge with no dependency failures cannot justify starvation. Count external
opportunities even when the scheduler ignores the item. The source remains
accountable through restarts. Liveness requires recurring opportunities,
not a guarantee of availability from an external provider.

```agda
Eventually : ℕ → (ℕ → Set) → Set
Eventually n goal = Σ ℕ (λ k → n ≤ k × goal k)

Recurring : History → (Frame → Bool) → Set
Recurring h available = ∀ n → Eventually n
  (λ k → Frame.running (h k) ≡ true × available (h k) ≡ true)

owner : L.SourceVersion → UUID
owner s = X.Experience.identity (SV.payload s)

Reviewed : S.World → L.SourceVersion → Set
Reviewed w s = Σ J.Version λ v →
  v ∈ J.World.histories (ledger w) (owner s) ×
  J.Version.source v ≡ SV.revision s ×
  V.Review.experienceID (J.Version.applied v) ≡ owner s ×
  V.Review.experienceID (J.Version.requested v) ≡ owner s ×
  V.Review.experienceRevision (J.Version.requested v) ≡ + SV.revision s ×
  V.Review.experienceRevision (J.Version.applied v) ≡ + SV.revision s ×
  V.ReviewValid (J.Version.requested v) × V.ReviewValid (J.Version.applied v)

Realized : Snapshot → UUID → LC.Candidate → Set
Realized s i (LC.belief key text memory origin) = Σ Belief λ b →
  b ∈ S.beliefs (Snp.store s) × B.identity b ≡ i × B.content b ≡ text ×
  B.memory b ≡ memory × Indexed s b
Realized s i (LC.patternCandidate key situation approach) = Σ G.PatternValues λ x →
  G.patternNode x ∈ S.nodes (Snp.store s) × T.identity x ≡ i ×
  T.situation x ≡ situation × T.approach x ≡ approach

Published : Snapshot → UUID → LC.Candidate → Set
Published s i c = Σ Registry.Entry λ entry →
  entry ∈ P.World.registry (L.World.publication (W.learning (Snp.store s))) ×
  Registry.Entry.experienceID entry ≡ i × Registry.Entry.declaration entry ≡ c ×
  Registry.Entry.retired entry ≡ false × Realized s (Registry.Entry.nodeID entry) c

Resolved : History → L.SourceVersion → ℕ → Set
Resolved h s n = Reviewed (db h n) s ⊎
  (Σ L.SourceVersion (λ newer → newer ∈ L.World.sources (W.learning (db h n)) ×
    owner newer ≡ owner s × SV.revision s < SV.revision newer)) ⊎
  owner s ∈ Frame.removed (h n)

record Acquisition (h : History) : Set where
  field durable : ∀ n s → s ∈ Frame.accepted (h n) →
          s ∈ L.World.sources (W.learning (db h n))
        resolves : Recurring h Frame.reviewAvailable →
          ∀ n s → s ∈ L.World.sources (W.learning (db h n)) → Eventually n (Resolved h s)
        publishes : ∀ n i v → v ∈ J.World.histories (ledger (db h (suc n))) i →
          ¬ (v ∈ J.World.histories (ledger (db h n)) i) →
          ∀ c → c ∈ V.Review.candidates (J.Version.requested v) → Published (at h (suc n)) i c
```

## 4. Retrieval effectiveness

The observer records the identities actually scored **before** truncation.
A limit of five permits returning five results, never considering only five
eligible vectors. A valid query receipt and an available compatible row
require participation even on a partially indexed collection. The returned
list must stay within scope. To prevent a system that always declines to
search, require a successful query receipt under the reference conditions
when the collection is ready.

This still says nothing about usefulness. For example, a search for vehicle
maintenance should be able to find advice about servicing cars. A reviewer
outside the ranking implementation selects a frozen corpus, relevance sets,
and a positive cutoff. Require at least one case where none of the expected
beliefs is a token hit. Measure recall separately on every case so easy
queries cannot conceal one failing project. Count distinct relevant IDs in
the first k positions. With two expected answers and one hit, the fraction
is one half regardless of repetitions. Cross multiplication avoids rounding.
Benchmark matches require a functioning provider. Failed attempts remain
subject to truthful reporting and cost limits, and cannot count as a
benchmark run. No particular quality threshold is chosen here.

```agda
candidates : Snapshot → Search → List Belief
candidates s a = pool (Snp.store s) (Q.Request.project (Search.request a))

ValidQuery : Snapshot → Search → Set
ValidQuery s a = Σ Receipt λ r → Search.queryReceipt a ≡ just r ×
  Q.Request.embeddingsEnabled (Search.request a) ≡ true ×
  nonblank (Q.Request.query (Search.request a)) ≡ true ×
  Receipt.input r ≡ Q.Request.query (Search.request a) ×
  Receipt.model r ≡ Snp.encoder s × Compatible (Snp.encoder s) (Receipt.output r)

Participates : Snapshot → Search → Set
Participates s a = ∀ b → b ∈ candidates s a → Indexed s b →
  B.identity b ∈ Search.scored a

record Mechanical (s : Snapshot) (a : Search) : Set where
  field
    includes : ValidQuery s a → Participates s a
    grounded : Search.scored a ≢ [] → ValidQuery s a
    excludes : ∀ i → i ∈ Search.scored a →
      Σ Belief (λ b → b ∈ candidates s a × B.identity b ≡ i × Indexed s b)
    once : R.unique (Search.scored a) ≡ Search.scored a
    visible : ∀ i → i ∈ Search.returned a → i ∈ ids (candidates s a)
    distinct : R.unique (Search.returned a) ≡ Search.returned a
    limited : ∀ k → Q.Request.limit (Search.request a) ≡ just k →
      length (Search.returned a) ≤ k

record Case : Set where
  field
    snapshot : Snapshot
    request : Q.Request
    k : ℕ
    expected : List UUID
    semantic : Q.Request.embeddingsEnabled request ≡ true
    named : nonblank (Q.Request.query request) ≡ true
    cutoff : Q.Request.limit request ≡ just k
    positive : 0 < k
    relevant : 0 < length expected
    distinct : R.unique expected ≡ expected
    visible : ∀ i → i ∈ expected →
      i ∈ ids (pool (Snp.store snapshot) (Q.Request.project request))

NoWords : R.Unicode → Case → Set
NoWords u c = ∀ i → i ∈ Case.expected c →
  ¬ (i ∈ R.tokenRanking u (Q.Request.query (Case.request c))
    (pool (Snp.store (Case.snapshot c)) (Q.Request.project (Case.request c))))

record Standard : Set where
  field
    profile : Text
    identified : nonblank profile ≡ true
    unicode : R.Unicode
    corpus : List Case
    paraphrase : Σ Case (λ c → c ∈ corpus × NoWords unicode c)
    numerator denominator : ℕ
    meaningful : 0 < numerator
    attainable : numerator ≤ denominator
    budget : Cost
    idleBytes peakBytes : ℕ
    ordered : idleBytes ≤ peakBytes

hits : Case → Search → ℕ
hits c a = length (filterᵇ (λ i → R.member i (take (Case.k c) (Search.returned a)))
  (Case.expected c))

Recall : Standard → Case → Search → Set
Recall p c a = Standard.numerator p * length (Case.expected c) ≤
  Standard.denominator p * hits c a

Matches : History → Case → ℕ → Search → Set
Matches h c n a = at h n ≡ Case.snapshot c × Search.request a ≡ Case.request c ×
  a ∈ Frame.searches (h n) × Frame.embeddingAvailable (h n) ≡ true

record Effectiveness (p : Standard) (h : History) : Set where
  field
    mechanics : ∀ n a → a ∈ Frame.searches (h n) → Mechanical (at h n) a
    service : ∀ n a → a ∈ Frame.searches (h n) →
      Frame.embeddingAvailable (h n) ≡ true →
      Q.Request.embeddingsEnabled (Search.request a) ≡ true →
      nonblank (Q.Request.query (Search.request a)) ≡ true →
      candidates (at h n) a ≢ [] →
      Covered (at h n) (Q.Request.project (Search.request a)) →
      Search.status a ≡ complete
    quality : ∀ c → c ∈ Standard.corpus p → ∀ n a → Matches h c n a →
      Search.status a ≡ complete × Recall p c a

-- Require an actual observation for every case in the evaluation run.
-- An ordinary user's session need not contain every benchmark query.
Exercises : Standard → History → Set
Exercises p h = ∀ c → c ∈ Standard.corpus p →
  Σ ℕ λ n → Σ Search (Matches h c n)
```

## 5. Recovery

A missing, stale, invalid or incompatible vector creates a continuing
obligation. It cannot disappear when a process exits. Require restoration
for every suffix with recurring service and a continuously eligible claim
under a stable encoder. Ignore harmless changes to confidence. A changed
claim starts its own obligation. Requiring the user to notice and run a
maintenance command would permit indefinite neglect. Count opportunities
independently of whether Mimir chose to start a repair.

```agda
Current : History → Belief → ℕ → Set
Current h b k = Σ Belief (λ c → c ∈ pool (db h k) nothing × SameClaim b c)

Restored : History → Belief → ℕ → Set
Restored h b k = Σ Belief (λ c → c ∈ pool (db h k) nothing ×
  SameClaim b c × Indexed (at h k) c)

Recovery : History → Set
Recovery h = Recurring h Frame.embeddingAvailable →
  ∀ n b → b ∈ pool (db h n) nothing → ¬ Indexed (at h n) b →
  (∀ k → n ≤ k → Current h b k × Snp.encoder (at h k) ≡ Snp.encoder (at h n)) →
  Eventually n (Restored h b)
```

## 6. Honest status

A successful provider call with one scored belief out of a hundred is
partial. The distinction belongs in the observation. If coverage cannot be
established, do not claim completeness. An empty result after a cutoff is different from an empty pool.
Empty means the eligible set itself
is empty. Unknown is reserved for an unverified measurement. Healthy refers
here to semantic readiness, including the ability to accept a query.

```agda
Full : Snapshot → Search → Set
Full s a = ValidQuery s a × candidates s a ≢ [] ×
  (∀ b → b ∈ candidates s a → Indexed s b × B.identity b ∈ Search.scored a)

record Honest (h : History) : Set where
  field
    ready : ∀ n → Frame.health (h n) ≡ healthy →
      Frame.running (h n) ≡ true × Frame.embeddingAvailable (h n) ≡ true ×
      Covered (at h n) nothing
    alarm : ∀ n → Frame.running (h n) ≡ true → ¬ Covered (at h n) nothing →
      Frame.health (h n) ≡ impaired
    success : ∀ n a → a ∈ Frame.searches (h n) → Search.status a ≡ complete →
      Full (at h n) a
    delivered : ∀ n a → a ∈ Frame.searches (h n) → Full (at h n) a →
      Search.status a ≡ complete
    vacant : ∀ n a → a ∈ Frame.searches (h n) → candidates (at h n) a ≡ [] →
      Search.status a ≡ empty
    noRows : ∀ n a → a ∈ Frame.searches (h n) →
      Search.status a ≡ empty → candidates (at h n) a ≡ []
    partial : ∀ n a → a ∈ Frame.searches (h n) → ValidQuery (at h n) a →
      Search.scored a ≢ [] → ¬ Full (at h n) a → Search.status a ≡ degraded
    offline : ∀ n a → a ∈ Frame.searches (h n) →
      candidates (at h n) a ≢ [] → Search.scored a ≡ [] →
      Search.status a ≡ unavailable ⊎ Search.status a ≡ unknown
```

## 7. Performance and 8. Resource consumption

A fast nearest-neighbour calculation can follow seconds of unrelated
database reads. Charge the full operation from admission through delivery,
including provider work, retries and both snapshots. Count all returned
database bytes and decoded records, even on an empty answer. This makes a
second complete read of every review visible. A reference environment and
supported workload envelope must be fixed independently before evaluation.
Changing the envelope after seeing a slow run invalidates the comparison.

Idle is measured after the externally specified settling interval with no
offered work. Background housekeeping does not reset that interval. Check
resident memory at idle and interval high-water marks including startup and
recovery, across the process and its owned workers. Averages can conceal
short spikes. Budgets are supplied in milliseconds, counts and bytes. An
unselected budget leaves the corresponding release claim open.

```agda
Within : Cost → Cost → Set
Within actual bound = Cost.elapsedMs actual ≤ Cost.elapsedMs bound ×
  Cost.roundTrips actual ≤ Cost.roundTrips bound ×
  Cost.bytesRead actual ≤ Cost.bytesRead bound ×
  Cost.rowsDecoded actual ≤ Cost.rowsDecoded bound

Performance : Standard → History → Set
Performance p h = ∀ n a → a ∈ Frame.searches (h n) →
  Within (Search.cost a) (Standard.budget p)

record Resources (p : Standard) (h : History) : Set where
  field
    idle : ∀ n → Frame.quiescent (h n) ≡ true → Frame.rssBytes (h n) ≤ Standard.idleBytes p
    peak : ∀ n → Frame.rssBytes (h n) ≤ Frame.peakBytes (h n) ×
      Frame.peakBytes (h n) ≤ Standard.peakBytes p

```

## The release obligation

Use the same named standard across histories. A run with no requests can
satisfy universal query bounds vacuously. An evaluation must therefore
include every benchmark case with service available and a running idle
sample. The separate proof for every admitted history must still cover
failures. The observer must retain all transitions, costs and requests,
including failures that would have disappeared from a success-only log.

```agda
record ApplicationCorrectness (p : Standard) (h : History) : Set where
  field
    preservation : Preservation h
    discoverability : Discoverability h
    acquisition : Acquisition h
    effectiveness : Effectiveness p h
    recovery : Recovery h
    honesty : Honest h
    performance : Performance p h
    resources : Resources p h

-- A verification run must also execute every independently selected case.
Evaluation : Standard → History → Set
Evaluation p h = ApplicationCorrectness p h × Exercises p h ×
  (Σ ℕ λ n → Frame.running (h n) ≡ true × Frame.quiescent (h n) ≡ true)
```
