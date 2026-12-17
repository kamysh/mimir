# When is a conversational proposal actionable?

A person can cancel while a question is in flight. Restore the previous finding
and keep the turn number consumed. Otherwise a late reply could replace a newer
offer.

If the operator cancels a pending question, the previous finding
returns and the spent turn stays spent.

Refunding cancelled turns is convenient but lets repeated
cancellations evade the turn limit.

A turn number and a review revision solve different problems. Two proposals may
concern exactly the same revision. A late reply to the first question must still
lose to the second. The conversation therefore carries both the current finding and
the phase of the interaction.

```agda
{-# OPTIONS --safe #-}
-- A single judge case. Only a deliberate choice on a displayed proposal
-- can request a write. Transport failure and human uncertainty are distinct.
module Mimir.JudgeConversation where

open import Data.Nat using (ℕ; suc; _≟_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Mimir.Text using (Text)
open import Mimir.UUIDGroups using (UUID)
open import Mimir.JudgeStatusProtocol using (Draft; DraftEffect; decideDraft; approve)

module Dialogue (Lesson : Set) where
  record Proposal : Set where
    constructor showLesson
    field exact : Draft Lesson
          evidence reason : Text

  data Finding : Set where
    question : Text → Finding
    offer : Proposal → Finding
    unavailable : Text → Finding

  data Phase : Set where
    reading waiting confirming : Phase
    failed : Text → Phase

  record Case : Set where
    constructor view
    field turn : ℕ
          phase : Phase
          finding : Finding
  open Case

  -- Fresh turn numbers are local to this conversation. Cancellation
  -- restores the preceding finding without reusing the cancelled number.
```

Suppose a reader cancels turn 7, then asks again. Reusing 7 would let the old answer
replace the new one while the screen says “waiting”. `ask` increments the counter on
a fresh request. `cancel` preserves it. `reply` first tests the phase and then the
number. Even a matching failure retains the last finding for comparison.

| Phase | Input | Consequence |
| --- | --- | --- |
| Waiting | Ask again | Keep the outstanding turn |
| Waiting | Different reply number | Keep waiting |
| Waiting | Matching unavailable result | Show failure with the prior finding |
| Reading an offer | Preview | Enter confirmation with that exact offer |
| Confirming | Cancel | Return to reading without a save |

```agda
  ask : Case → Case
  ask (view n waiting f) = view n waiting f
  ask (view n _ f) = view (suc n) waiting f

  cancel : Case → Case
  cancel (view n waiting f) = view n reading f
  cancel (view n confirming f) = view n reading f
  cancel (view n (failed _) f) = view n reading f
  cancel c = c

  reply : Case → ℕ → Finding → Case
  reply (view n waiting old) k next with n ≟ k
  ... | no _ = view n waiting old
  ... | yes _ with next
  ...   | unavailable why = view n (failed why) old
  ...   | answer = view n reading answer
  reply c _ _ = c

  preview : Case → Case
  preview (view n reading (offer p)) = view n confirming (offer p)
  preview c = c

  data Choice : Set where
    keep dismiss defer : Choice

  data Result : Set where
    unchanged declined : Result
    checked : DraftEffect Lesson → Result

```

Confirmation has two independent gates. The operator must choose to keep the offer,
and the draft check must still authorize that lesson. Treating any exit from
confirmation as acceptance would make Escape a write operation.
`confirmationChecksExactLesson` identifies the object checked and
`decliningDoesNotSubmit` covers the refusal path.

```agda
  decide : Case → Choice → UUID → ℕ → ℕ → Result
  decide (view n confirming (offer p)) keep id src prior =
    checked (decideDraft (Proposal.exact p) approve id src prior)
  decide (view n confirming (offer p)) dismiss _ _ _ = declined
  decide _ _ _ _ _ = unchanged

  cancelledReplyIgnored : ∀ n old k answer →
    reply (cancel (view n waiting old)) k answer ≡ view n reading old
  cancelledReplyIgnored n old k answer = refl

  unrelatedReplyIgnored : ∀ n old k answer → n ≢ k →
    reply (view n waiting old) k answer ≡ view n waiting old
  unrelatedReplyIgnored n old k answer different with n ≟ k
  ... | yes same = ⊥-elim (different same)
  ... | no _ = refl

  failureKeepsFinding : ∀ n old why →
    reply (view n waiting old) n (unavailable why) ≡ view n (failed why) old
  failureKeepsFinding n old why with n ≟ n
  ... | yes _ = refl
  ... | no unequal = ⊥-elim (unequal refl)

  cannotDecideWhileWaiting : ∀ n f choice id src prior →
    decide (view n waiting f) choice id src prior ≡ unchanged
  cannotDecideWhileWaiting n f choice id src prior = refl

  noImplicitAcceptance : ∀ n f choice id src prior →
    decide (view n reading f) choice id src prior ≡ unchanged
  noImplicitAcceptance n f choice id src prior = refl

  failureRequiresRecovery : ∀ n why f choice id src prior →
    decide (view n (failed why) f) choice id src prior ≡ unchanged
  failureRequiresRecovery n why f choice id src prior = refl

  confirmationChecksExactLesson : ∀ n p id src prior →
    decide (preview (view n reading (offer p))) keep id src prior ≡
    checked (decideDraft (Proposal.exact p) approve id src prior)
  confirmationChecksExactLesson n p id src prior = refl

  decliningDoesNotSubmit : ∀ n p id src prior →
    decide (preview (view n reading (offer p))) dismiss id src prior ≡ declined
  decliningDoesNotSubmit n p id src prior = refl
```
