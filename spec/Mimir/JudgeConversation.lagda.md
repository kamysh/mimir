# When is a conversational proposal actionable?

A person can cancel while a question is in flight. Restore the previous finding
and keep the turn number consumed. Otherwise a late reply could replace a newer
offer.

Keep a discussion, a request for a fresh draft and permission to save distinct. A
displayed draft names its exact observation and prior review. Only a deliberate
decision on that draft can request publication. Keep the prior finding on failure
or cancellation. Recheck authority before submitting.

**Example.** A person reads a draft, asks a follow-up and closes the conversation.
Nothing authorizes a save. If another reviewer changes the decision while the
first person is reading, reopen the current decision before trying again.

**Tradeoffs.** Treating any reply as approval would reduce interaction but turn
questions into unintended writes. A separate confirmation takes another action and
preserves the meaning of consent.

## Formal specification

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
