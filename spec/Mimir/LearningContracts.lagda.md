# Which changes to learning records are coherent?

Separate what a caller must provide from what the storage operation guarantees.
An assigned identity must come from a successful recording, never from the
caller’s assumption.

Correcting the source leaves its identity intact while making the previous acknowledgement stale.

Resetting all version counters simplifies replacement but allows an old request to match a new source. Monotone versions retain that distinction.

Imagine changing yesterday’s judgment from support to disagreement. Adding a
negative vote would leave yesterday’s positive vote in force. The ownership
functions give the review a place to replace its own contribution without disturbing
a neighboring experience. The retraction and foreign-write laws protect different
sides of that boundary.

```agda
{-# OPTIONS --safe #-}
-- General contracts for the Rust learning port. Identity keys are explicit
-- in the contracts; versions remain numbers.
module Mimir.LearningContracts where

open import Data.Nat using (ℕ; zero; suc; _≟_; _≤_; s≤s)
open import Data.Nat.Properties using (suc-injective; ≤-refl; m≤n⇒m≤1+n; <⇒≢)
open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans)
open import Data.Empty using (⊥-elim)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)

not-successor : ∀ n → n ≢ suc n
not-successor zero ()
not-successor (suc n) eq = not-successor n (suc-injective eq)

-- Pointwise equality avoids function extensionality or other added axioms.
module OwnershipWith (Key Value : Set) (_≟Key_ : DecidableEquality Key) where
  World = Key → Value

  write : Key → Value → World → World
  write key value world queried with queried ≟Key key
  ... | yes _ = value
  ... | no _ = world queried

  write-own : ∀ key value world → write key value world key ≡ value
  write-own key value world with key ≟Key key
  ... | yes _ = refl
  ... | no neq = ⊥-elim (neq refl)

  write-other : ∀ key other value world → other ≢ key →
    write key value world other ≡ world other
  write-other key other value world neq with other ≟Key key
  ... | yes eq = ⊥-elim (neq eq)
  ... | no _ = refl

  -- Replacement discards every earlier contribution from this identity.
  replacement-forgets-old : ∀ key newer older world queried →
    write key newer (write key older world) queried ≡ write key newer world queried
  replacement-forgets-old key newer older world queried with queried ≟Key key
  ... | yes _ = refl
  ... | no neq = write-other key queried older world neq

  -- Removing a review restores the independent base at that identity.
  retraction-restores-base : ∀ key value (base : World) world queried →
    write key (base key) (write key value world) queried ≡
    write key (base key) world queried
  retraction-restores-base key value base world queried =
    replacement-forgets-old key (base key) value world queried

  scoped : (Key → Key) → Key → World → World → World
  scoped owner project before proposed id with owner id ≟Key project
  ... | yes _ = proposed id
  ... | no _ = before id

  foreign-write-refused : ∀ owner project before proposed id → owner id ≢ project →
    scoped owner project before proposed id ≡ before id
  foreign-write-refused owner project before proposed id neq with owner id ≟Key project
  ... | yes eq = ⊥-elim (neq eq)
  ... | no _ = refl

module Ownership (Value : Set) = OwnershipWith ℕ Value _≟_

-- A candidate's stable key is (experience, local candidate key). The assigned
-- node ID (belief or pattern) is retained when the contribution is retracted.
-- Kind/content validation precedes reservation in the adapter. These identity
-- laws do not turn a pattern declaration into an observed successful use.
module Candidates where
  open Ownership (Maybe ℕ) renaming (World to Slots)
  Registry = ℕ → Slots

  bind : ℕ → ℕ → ℕ → Registry → Registry
  bind experience key fresh registry = Ownership.write Slots experience
    (write key (just fresh) (registry experience)) registry

  bind-own : ∀ experience key fresh registry →
    bind experience key fresh registry experience key ≡ just fresh
  bind-own experience key fresh registry =
    trans (cong (λ slots → slots key)
      (Ownership.write-own Slots experience (write key (just fresh) (registry experience)) registry))
      (write-own key (just fresh) (registry experience))

  reserve : ℕ → ℕ → ℕ → Registry → Registry
  reserve experience key fresh registry with registry experience key
  ... | just existing = registry
  ... | nothing = bind experience key fresh registry

  existing-identity-stable : ∀ experience key fresh registry existing →
    registry experience key ≡ just existing →
    reserve experience key fresh registry ≡ registry
  existing-identity-stable experience key fresh registry existing eq
    rewrite eq = refl

  reserve-own : ∀ experience key fresh registry → registry experience key ≡ nothing →
    reserve experience key fresh registry experience key ≡ just fresh
  reserve-own experience key fresh registry absent rewrite absent =
    trans (cong (λ slots → slots key)
      (Ownership.write-own Slots experience (write key (just fresh) (registry experience)) registry))
      (write-own key (just fresh) (registry experience))

  reserve-idempotent : ∀ experience key fresh registry →
    reserve experience key fresh (reserve experience key fresh registry) ≡
    reserve experience key fresh registry
  reserve-idempotent experience key fresh registry with registry experience key in eq
  ... | just existing = existing-identity-stable experience key fresh registry existing eq
  ... | nothing = existing-identity-stable experience key fresh
      (bind experience key fresh registry) fresh
      (bind-own experience key fresh registry)

  reserve-preserves-other-experience : ∀ experience other key fresh registry →
    other ≢ experience →
    reserve experience key fresh registry other ≡ registry other
  reserve-preserves-other-experience experience other key fresh registry neq
    with registry experience key
  ... | just existing = refl
  ... | nothing = Ownership.write-other Slots experience other
    (write key (just fresh) (registry experience)) registry neq

  reserve-preserves-other-key : ∀ experience key other fresh registry → other ≢ key →
    reserve experience key fresh registry experience other ≡ registry experience other
  reserve-preserves-other-key experience key other fresh registry neq
    with registry experience key
  ... | just existing = refl
  ... | nothing = trans
    (cong (λ slots → slots other)
      (Ownership.write-own Slots experience (write key (just fresh) (registry experience)) registry))
    (write-other key other (just fresh) (registry experience) neq)

-- Separate immutable identity from the current source/review pointers.
module Revision (Payload : Set) (same : DecidableEquality Payload) where
  record Cell : Set where
    constructor cell
    field
      project : Text
      current review acknowledged : ℕ
      contribution : Maybe Payload
      -- A future acknowledgement cannot be loaded as an admitted state.
      ordered : acknowledged ≤ current
  open Cell

  commit : Cell → Payload → Cell
  commit s payload = cell (project s) (current s) (suc (review s))
    (current s) (just payload) ≤-refl

  correct : Cell → Cell
  correct s = cell (project s) (suc (current s)) (review s) (acknowledged s) nothing
    (m≤n⇒m≤1+n (ordered s))

  active : Cell → Maybe Payload
  active s with acknowledged s ≟ current s
  ... | yes _ = contribution s
  ... | no _ = nothing

```

Suppose the source is current and reviewed and the review counter is 6. A request
carrying 5 may be the original request whose reply was lost. A request carrying 6
may be an intentional repeat. Both may be recognized when their payload agrees. An
older counter cannot establish the same continuity. `submit` checks project and
source first, so matching text cannot revive a stale source.

| Conditions after owner and source match | Decision |
| --- | --- |
| Same acknowledged payload with current or immediately preceding expectation | Return existing cell |
| Different payload with current expectation and valid targets | Commit a successor |
| No replay and stale expectation or invalid targets | Refuse |

```agda
  replay : Cell → ℕ → Payload → Bool
  replay s expected payload with contribution s
  ... | nothing = false
  ... | just old with same payload old | acknowledged s ≟ current s
  ...   | no _ | _ = false
  ...   | yes _ | no _ = false
  ...   | yes _ | yes _ with suc expected ≟ review s
  ...     | yes _ = true
  ...     | no _ with expected ≟ review s
  ...       | yes _ = true
  ...       | no _ = false

  submit : Cell → Text → ℕ → ℕ → Payload → Bool → Maybe Cell
  submit s owner source expected payload validTargets
    with owner ≟Text project s | source ≟ current s
  ... | no _ | _ = nothing
  ... | yes _ | no _ = nothing
  ... | yes _ | yes _ with replay s expected payload
  ...   | true = just s
  ...   | false with expected ≟ review s | validTargets
  ...     | yes _ | true = just (commit s payload)
  ...     | yes _ | false = nothing
  ...     | no _ | _ = nothing

  stale-source-refused : ∀ s owner source expected payload valid → source ≢ current s →
    submit s owner source expected payload valid ≡ nothing
  stale-source-refused s owner source expected payload valid neq
    with owner ≟Text project s | source ≟ current s
  ... | no _ | _ = refl
  ... | yes _ | no _ = refl
  ... | yes _ | yes eq = ⊥-elim (neq eq)

  foreign-project-refused : ∀ s owner source expected payload valid → owner ≢ project s →
    submit s owner source expected payload valid ≡ nothing
  foreign-project-refused s owner source expected payload valid neq
    with owner ≟Text project s | source ≟ current s
  ... | no _ | _ = refl
  ... | yes eq | _ = ⊥-elim (neq eq)

  -- The commit returns acknowledgement and contribution together.
  commit-acknowledges-current : ∀ s payload → acknowledged (commit s payload) ≡ current s
  commit-acknowledges-current s payload = refl

  commit-preserves-project : ∀ s payload → project (commit s payload) ≡ project s
  commit-preserves-project s payload = refl

  correction-retracts : ∀ s → contribution (correct s) ≡ nothing
  correction-retracts s = refl

  correction-is-pending : ∀ s → acknowledged (correct s) ≢ current (correct s)
  correction-is-pending s = <⇒≢ (s≤s (ordered s))

  correction-preserves-acknowledged : ∀ s → acknowledged (correct s) ≡ acknowledged s
  correction-preserves-acknowledged s = refl

  stale-contribution-inactive : ∀ s → acknowledged s ≢ current s → active s ≡ nothing
  stale-contribution-inactive s neq with acknowledged s ≟ current s
  ... | yes eq = ⊥-elim (neq eq)
  ... | no _ = refl

  replay-after-commit : ∀ s payload → replay (commit s payload) (review s) payload ≡ true
  replay-after-commit s payload with same payload payload | current s ≟ current s
  ... | no neq | _ = ⊥-elim (neq refl)
  ... | yes _ | no neq = ⊥-elim (neq refl)
  ... | yes _ | yes _ with suc (review s) ≟ suc (review s)
  ...   | yes _ = refl
  ...   | no neq = ⊥-elim (neq refl)

  exact-retry-no-new-commit : ∀ s payload valid →
    submit (commit s payload) (project s) (current s) (review s) payload valid ≡
    just (commit s payload)
  exact-retry-no-new-commit s payload valid
    with project s ≟Text project s | current s ≟ current s
  ... | no neq | _ = ⊥-elim (neq refl)
  ... | yes _ | no neq = ⊥-elim (neq refl)
  ... | yes _ | yes _ rewrite replay-after-commit s payload = refl

  stale-review-refused : ∀ s owner source expected payload valid →
    replay s expected payload ≡ false → expected ≢ review s →
    submit s owner source expected payload valid ≡ nothing
  stale-review-refused s owner source expected payload valid noReplay neq
    with owner ≟Text project s | source ≟ current s
  ... | no _ | _ = refl
  ... | yes _ | no _ = refl
  ... | yes _ | yes _ rewrite noReplay with expected ≟ review s | valid
  ...   | yes eq | _ = ⊥-elim (neq eq)
  ...   | no _ | _ = refl

  invalid-targets-refused : ∀ s owner source expected payload →
    replay s expected payload ≡ false →
    submit s owner source expected payload false ≡ nothing
  invalid-targets-refused s owner source expected payload noReplay
    with owner ≟Text project s | source ≟ current s
  ... | no _ | _ = refl
  ... | yes _ | no _ = refl
  ... | yes _ | yes _ rewrite noReplay with expected ≟ review s
  ...   | yes _ = refl
  ...   | no _ = refl

  committed-contribution-active : ∀ s payload → active (commit s payload) ≡ just payload
  committed-contribution-active s payload with current s ≟ current s
  ... | yes _ = refl
  ... | no neq = ⊥-elim (neq refl)

-- Independent manual data is never owned by a review.
module ManualFrame (Manual Evidence : Set) where
  record State : Set where
    constructor frame
    field
      manual : Manual
      owned : ℕ → Evidence
  change : ℕ → Evidence → State → State
  change id value s = frame (State.manual s)
    (Ownership.write Evidence id value (State.owned s))
  manual-preserved : ∀ id value s → State.manual (change id value s) ≡ State.manual s
  manual-preserved id value s = refl

```

Even a well formed statement of success can be an assertion by the reporting agent.
`counts` asks about its origin as well as its outcome. The two final laws protect
against treating unknown as failure and treating an assertion as observed
effectiveness.

```agda
module Outcomes where
  open import Data.Product using (_×_; _,_)
  data Outcome : Set where success failure unknown : Outcome
  data Source : Set where toolResult userFeedback agentReport : Source

  -- These are caller-reported provenance classes, not authenticated evidence.
  counts : Source → Outcome → ℕ × ℕ
  counts agentReport _ = 0 , 0
  counts toolResult success = 1 , 0
  counts toolResult failure = 0 , 1
  counts toolResult unknown = 0 , 0
  counts userFeedback success = 1 , 0
  counts userFeedback failure = 0 , 1
  counts userFeedback unknown = 0 , 0

  unknown-is-not-success-or-failure : ∀ source → counts source unknown ≡ (0 , 0)
  unknown-is-not-success-or-failure toolResult = refl
  unknown-is-not-success-or-failure userFeedback = refl
  unknown-is-not-success-or-failure agentReport = refl

  assertion-is-not-observation : ∀ outcome → counts agentReport outcome ≡ (0 , 0)
  assertion-is-not-observation outcome = refl
```
