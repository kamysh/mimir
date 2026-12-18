# Which requests should Mimir retry automatically?

Mimir executes tools. Asking it to submit a review supplies no review.
For example, a question asking the host to save a conclusion cannot be
answered by a person. [Turn admission](JudgeRevision.lagda.md) rejects
the entire turn before dispatch, gives one correction and stops locally
if the corrected turn is still invalid. Every adapter and the runner share
this budget. Restarting the conversation after every failure would create
an unbounded provider bill. The watcher excludes that revision for the
session until an explicit retry, configuration reload, restart or change of
revision. No invalid message, transcript, review or operator task is saved.

A valid response after correction still has to pass normal review admission.
A draft requested by a person still requires their approval. Replaying old
dialogue would risk repeating the same request. Start from the current
evidence and genuine saved answers for that revision.

A protocol mistake has an owner. If the evaluator says “ask the host to save this”,
the missing input is the finding itself. The operator has no fact to supply.
Starting a fresh evaluation on every such instruction would also give the evaluator
an unlimited series of first attempts. `Attempt` therefore counts the opportunity to
correct across error kinds. `bounded` starts from any stage, including one already
paused.

```agda
{-# OPTIONS --safe #-}
module Mimir.HandoffRecovery where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text)
open import Data.String using (toList)
open import Mimir.SourceReview using (_≟Text_)
open import Relation.Nullary using (yes; no)

data Attempt : Set where
  initial correcting paused : Attempt

reject : Attempt → Attempt
reject initial = correcting
reject _ = paused

bounded : ∀ stage → reject (reject stage) ≡ paused
bounded initial = refl
bounded correcting = refl
bounded paused = refl
```

## Which historical records can be released?

A stored obstacle described why the old evaluator stopped. Earlier versions
could label that explanation as a request to the user even when the user
had nothing to do. The current evaluator protocol rejects every obstacle.
Apply that same rule to the saved request. For example, an obstacle saying
the review is ready to submit goes back to automatic review even if it names
the user. The old label cannot turn an explanation into a question.

Keep a question addressed to the user open, including an older question
without a declared need. A question addressed to the host returns to
automatic review. Never offer to save an answer to an obsolete request, even
if someone opened the screen before the watcher scanned the database.
Only a user question admits a new answer. Earlier answers remain evidence.

Keeping all user-labelled obstacles would perpetuate false requests.
Searching their prose for keywords would make recovery depend on phrasing.
Discarding every dialogue would lose genuine questions. Reassessment costs
another evaluation. It can produce a fresh question if information is really
missing. It cannot infer the answer from the obstacle or mark a review saved.

Older edit cases without dialogue used two exact sentences as reason codes.
Match the whole code. A missing review alone is insufficient evidence.
Backend faults and unrelated corrections keep their existing procedure.

```agda
data Reason : Set where
  question obstacle : (toHost : Bool) → Reason
  editWithoutDialogue : Text → Reason
  other : Reason

firstCode secondCode : Text
firstCode = toList "The judge delegated a tool action to its host and stopped without submitting a review."
secondCode = toList "The judge asked the host to execute prose twice. The dispatcher requires a call with a tool name and JSON arguments."

automatic : Reason → Bool
automatic (question recipient) = recipient
automatic (obstacle _) = true
automatic other = false
automatic (editWithoutDialogue text) with text ≟Text firstCode
... | yes _ = true
... | no _ with text ≟Text secondCode
...   | yes _ = true
...   | no _ = false

```

Two predicates are needed for old records. An item can be ineligible for a human
answer without being safe to release automatically. Consider a service failure.
Asking a person for a review would be pointless, but retrying without restoring
service could fail indefinitely. Read the cases of `automatic` and `answerable`
separately before following the release path.

```agda
answerable : Reason → Bool
answerable (question false) = true
answerable _ = false

automaticCannotBeAnswered : ∀ reason → automatic reason ≡ true → answerable reason ≡ false
automaticCannotBeAnswered (question false) ()
automaticCannotBeAnswered (question true) _ = refl
automaticCannotBeAnswered (obstacle _) _ = refl
automaticCannotBeAnswered (editWithoutDialogue _) _ = refl
automaticCannotBeAnswered other _ = refl
```

## Retire the request without claiming success

For example, two questions can belong to one observation. Cancel only
the matching notification source, incident key (including question identity)
and active failure code. Remove the delivery and deadline silently, even
if mail is disabled. A recovery email would falsely claim a review was
saved. Before delivery use the last local report to retire known handoffs.
Reconcile again against the database during scans. Mail already in transit
cannot be recalled.

Cancel before releasing the stored case. If that fails leave the case for
another scan. If interrupted after cancellation, repeating it is harmless.
Compare the original stored case on release so a replacement survives.
Delete an empty hold. When answers exist retain them in the existing
answered state without an open question. Keeping the original hold blocks
the scanner. Deleting all its answers loses evidence. The ordinary queue
decides eligibility from the current revision and confirmed review status.
A newer or already reviewed revision must never be submitted by this cleanup.

```agda
cancel : ∀ {A : Set} → Bool → Maybe A → Maybe A
cancel true _ = nothing
cancel false mail = mail

repeatSafe : ∀ {A : Set} match (mail : Maybe A) →
  cancel match (cancel match mail) ≡ cancel match mail
repeatSafe true _ = refl
repeatSafe false _ = refl

unrelatedSurvives : ∀ {A : Set} (mail : Maybe A) → cancel false mail ≡ mail
unrelatedSurvives _ = refl

data Hold (A : Set) : Set where
  unchanged released : Hold A
  answersOnly : List A → Hold A

resume : ∀ {A : Set} → List A → Hold A
resume [] = released
resume xs@(_ ∷ _) = answersOnly xs

release : ∀ {A : Set} → Reason → Bool → Bool → List A → Hold A
release reason cancelled current answers with automatic reason
... | false = unchanged
... | true with cancelled | current
...   | true | true = resume answers
...   | _ | _ = unchanged

obstacleRecovery : ∀ {A : Set} recipient (answers : List A) →
  release (obstacle recipient) true true answers ≡ resume answers
obstacleRecovery recipient answers = refl

userQuestionSurvives : ∀ {A : Set} cancelled current (answers : List A) →
  release (question false) cancelled current answers ≡ unchanged
userQuestionSurvives _ _ _ = refl

preserveAnswers : ∀ {A : Set} reason (a : A) rest → automatic reason ≡ true →
  release reason true true (a ∷ rest) ≡ answersOnly (a ∷ rest)
preserveAnswers reason a rest yesHost rewrite yesHost = refl

protectOther : ∀ {A : Set} reason cancelled current (answers : List A) →
  automatic reason ≡ false → release reason cancelled current answers ≡ unchanged
protectOther reason cancelled current answers human rewrite human = refl

guard : ∀ {A : Set} reason cancelled current (answers : List A) →
  (cancelled ≡ true → current ≡ false) →
  release reason cancelled current answers ≡ unchanged
guard reason cancelled current answers safe with automatic reason
... | false = refl
... | true with cancelled | current
...   | false | _ = refl
...   | true | false = refl
...   | true | true with safe refl
...     | ()

eligible : Bool → Bool → Bool
eligible true true = true
eligible _ _ = false

skipReviewed : ∀ current → eligible current false ≡ false
skipReviewed true = refl
skipReviewed false = refl
```
