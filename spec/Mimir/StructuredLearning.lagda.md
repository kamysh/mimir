# One observation, one proposed lesson

Contract 5 governs new submissions. Older experience and review records
describe the stored ledger. A reporter cannot send that internal representation
to bypass admission. For example, “use a cache” alone gives a judge neither a
workload nor an observation. Require the conditions, the decision and its
rationale, what was expected, what actually happened and where the suggested
lesson applies. A failed action can teach as much as a successful one.
An unknown result cannot establish either.

```agda
{-# OPTIONS --safe #-}
module Mimir.StructuredLearning where

open import Data.String using (toList)
open import Data.Nat using (ℕ; suc)
open import Data.List using (List; length)
open import Data.Fin using (Fin)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_)
open import Data.Rational using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
import Data.Empty
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Relation.Nullary using (yes; no)
open import Mimir.Text using (Text; Nonblank)

Field = Σ Text Nonblank
data Outcome : Set where success failure : Outcome

data Evidence : Set where
  measurement : (metric : Field) (value : ℚ) (unit conditions : Field) → Evidence
  comparison : (metric : Field) (baseline result : ℚ) (unit conditions : Field) → Evidence
  verification : (property method expected actual : Field) → Evidence
  fault : (operation error diagnostic : Field) → Evidence
  userFeedback : (decision feedback : Field) → Evidence
  counterexample : (claim conditions observation : Field) → Evidence

record Proposal : Set where
  constructor proposal
  field
    project problem : Field
    conditions : Field × List Field
    decision reasoning expectation observation : Field
    outcome : Outcome
    lesson applicability : Field
    first : Evidence
    rest : List Evidence
    usedPattern : Maybe UUID
```

A comparison shares one unit and workload. “500 ms before, 300 ms after”
is useful only if the workload is specified. Numbers denote finite values.
User feedback can settle a preference without being a benchmark. Mimir can
check the shape and the citation. The independent judge must check credibility,
compare existing knowledge and narrow overbroad claims. A citation indexes
the submitted evidence, so an invented position cannot authorize publication.

## Another observation or another procedure?

A second operator uses the same process check after a restart and observes
that the client now runs the expected executable. This is fresh evidence
for the procedure. Calling it a duplicate loses that observation. Publishing
another procedure splits the history between two search results. Use
`reinforce` with a citation and rationale. A failed attempt contributes a
failure under the same rule. Reserve `duplicate` for repeated evidence.

One incident describes one proposed lesson. When the reporter identifies
the procedure actually tried, the judge cannot create a procedure from
that use or redirect its outcome. A new procedure requires a distinct
unlinked proposal. An identifier inferred from a search hit would falsely
credit mere retrieval. The judge compares the evidence and prior guidance
to decide independence. Mimir checks the recorded target, project, outcome
and citation. Belief decisions remain separate.

```agda
data Effect (p : Proposal) : Set where
  belief : (content supportingPassage : Field) → Effect p
  procedure : Proposal.usedPattern p ≡ nothing → (situation approach : Field) → Effect p
  credit : (id : UUID) → Proposal.usedPattern p ≡ just id → Effect p
  confirm contradict : (existingBelief : Field) → Effect p

data Choice : Set where accept reinforce support defeat redundant unsupported : Choice

choiceText : Choice → Text
choiceText accept = toList "accept"
choiceText reinforce = toList "reinforce"
choiceText support = toList "confirm"
choiceText defeat = toList "contradict"
choiceText unsupported = toList "reject"
choiceText redundant = toList "duplicate"

data Discard : Set where reject duplicate : Discard

data Decision (p : Proposal) : Set where
  publish : Field → Fin (suc (length (Proposal.rest p))) → Effect p → Decision p
  discard : Field → Discard → Decision p

record Accepted : Set where
  constructor accepted
  field
    input : Proposal
    reason : Field
    citation : Fin (suc (length (Proposal.rest input)))
    effect : Effect input

record Slot : Set where
  constructor slot
  field
    active : Maybe Accepted
    pending : Maybe Proposal
    serial : ℕ

submit : Slot → Proposal → Slot
submit (slot a _ n) p = slot a (just p) (suc n)

finish : ∀ {p} → Maybe Accepted → ℕ → Decision p → Slot
finish {p} a n (publish reason i e) = slot (just (accepted p reason i e)) nothing n
finish a n (discard _ _) = slot a nothing n

data Transition : Slot → Slot → Set where
  admit : ∀ s p → Transition s (submit s p)
  retryOrFault : ∀ s → Transition s s
  judge : ∀ a n p (d : Decision p) →
    Transition (slot a (just p) n) (finish a n d)

pending-invisible : ∀ s p → Slot.active (submit s p) ≡ Slot.active s
pending-invisible (slot a q n) p = refl

final : ∀ {p} a n (d : Decision p) → Slot.pending (finish a n d) ≡ nothing
final a n (publish _ _ _) = refl
final a n (discard _ _) = refl

discard-preserves : ∀ p a n r k → finish {p} a n (discard r k) ≡ slot a nothing n
discard-preserves p a n r k = refl

publication : ∀ p a n r i e →
  Slot.active (finish {p} a n (publish r i e)) ≡ just (accepted p r i e)
publication p a n r i e = refl
```

The slot belongs to a server-assigned incident. Serialize admission and
judgment. Require revision zero and no ID on creation, or an existing ID and
its current positive revision on correction. Match identical submissions
before allocating another identity. Only the judge can finish the pinned
revision. A transport error leaves it pending. The active slot alone affects
ranking. Replacing it on admission would let a rejected correction erase a
previously verified result. Keep a high-water mark across discarded corrections
so that a delayed judge cannot approve a different proposal under a reused
revision. Delete the discarded version and remove the incident if empty.
No follow-up question or empty review is a final learning result.

## One contribution per incident

The active revision supplies the observation. A review records why it was
accepted. Counting the review again would double the sample. Each independent
incident has its own slot. Replacing a success with a failure in one slot
therefore changes exactly that observation. A retry reads the same slot.

```agda
useAt : UUID → Maybe UUID → Outcome → Maybe Outcome
useAt id nothing result = nothing
useAt id (just target) result with id ≟UUID target
... | yes _ = just result
... | no _ = nothing

contribution : UUID → Slot → Maybe Outcome
contribution id (slot nothing _ _) = nothing
contribution id (slot (just a) _ _) =
  useAt id (Proposal.usedPattern (Accepted.input a)) (Proposal.outcome (Accepted.input a))

reinforcedOnce : ∀ p id link a n reason i →
  contribution id (finish {p} a n (publish reason i (credit id link))) ≡ just (Proposal.outcome p)
reinforcedOnce p id link a n reason i = same (Proposal.usedPattern p) link
  where
  same : ∀ target → target ≡ just id → useAt id target (Proposal.outcome p) ≡ just (Proposal.outcome p)
  same .(just id) refl with id ≟UUID id
  ... | yes _ = refl
  ... | no unequal = Data.Empty.⊥-elim (unequal refl)

otherProcedureUncredited : ∀ p id link a n reason i other → other ≢ id →
  contribution other (finish {p} a n (publish reason i (credit id link))) ≡ nothing
otherProcedureUncredited p id link a n reason i other different = absent (Proposal.usedPattern p) link
  where
  absent : ∀ target → target ≡ just id → useAt other target (Proposal.outcome p) ≡ nothing
  absent .(just id) refl with other ≟UUID id
  ... | yes same = Data.Empty.⊥-elim (different same)
  ... | no _ = refl

pendingKeepsOutcome : ∀ id s p → contribution id (submit s p) ≡ contribution id s
pendingKeepsOutcome id (slot nothing _ _) p = refl
pendingKeepsOutcome id (slot (just a) _ _) p = refl
```
