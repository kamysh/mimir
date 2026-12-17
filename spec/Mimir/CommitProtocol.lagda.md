# What must the caller learn after a commit?

A commit and delivery of its reply are separate events. A caller who receives a
result needs evidence of that publication. A lost connection alone cannot
establish a rollback.

Keep preparation private. Serialize conflicting changes under the required lock,
make the entire change visible on commit and release resources on every exit. A
refusal before publication leaves the old business state available. A lost reply
requires an authoritative observation whenever commit is possible.

**Example.** A connection breaks while a review is saving. If a later read shows
the new review, a second save would duplicate the work. If the transaction rolled
back, a fresh request must start with current evidence.

**Tradeoffs.** Saving a checkpoint after each step could reduce repeated work. It
would expose incomplete changes and require rules for invalidating partial
evidence. Starting again costs preparation time but keeps one clear point of
visibility. A component that assumes reliable commit delivery must state that
assumption.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- A committed publication is delivered to the client; an unsuccessful
-- transaction leaves the earlier state intact.
module Mimir.CommitProtocol where

open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
open import Mimir.LearningContracts
open import Mimir.Text using (Text)

module ReviewCommit (Payload : Set) (same : DecidableEquality Payload) where
  module R = Revision Payload same
  open R using (Cell; cell)

  record Request : Set where
    constructor request
    field owner : Text; source expected : ℕ; payload : Payload; validTargets : Bool
  open Request

  data Delivery : Set where
    abortBeforeCommit commitDeliverReceipt : Delivery

  data Observation : Set where
    refused : Observation
    notCommitted : Observation
    acknowledged : Cell → Observation

  record Outcome : Set where
    constructor outcome
    field durable : Cell; observation : Observation
  open Outcome

  planned : Cell → Request → Maybe Cell
  planned before r = R.submit before (owner r) (source r) (expected r) (payload r) (validTargets r)

  publish : Cell → Maybe Cell → Delivery → Outcome
  publish before nothing delivery = outcome before refused
  publish before (just after) abortBeforeCommit = outcome before notCommitted
  publish before (just after) commitDeliverReceipt = outcome after (acknowledged after)

  attempt : Cell → Request → Delivery → Outcome
  attempt before r delivery = publish before (planned before r) delivery

  -- A definite refusal proves the durable cell is unchanged.
  refusedPreserves : ∀ before proposal delivery →
    observation (publish before proposal delivery) ≡ refused →
    durable (publish before proposal delivery) ≡ before
  refusedPreserves before nothing delivery proof = refl
  refusedPreserves before (just after) abortBeforeCommit ()
  refusedPreserves before (just after) commitDeliverReceipt ()

  receiptIsDurable : ∀ before proposal delivery receipt →
    observation (publish before proposal delivery) ≡ acknowledged receipt →
    durable (publish before proposal delivery) ≡ receipt
  receiptIsDurable before nothing delivery receipt ()
  receiptIsDurable before (just after) abortBeforeCommit receipt ()
  receiptIsDurable before (just after) commitDeliverReceipt .after refl = refl

  -- Repeating the same review cannot apply its evidence twice.
  originalRequest : Cell → Payload → Bool → Request
  originalRequest before p valid = request (R.Cell.project before)
    (R.Cell.current before) (R.Cell.review before) p valid

  exactRetryPlan : ∀ before p valid →
    planned (R.commit before p) (originalRequest before p valid) ≡ just (R.commit before p)
  exactRetryPlan before p valid = R.exact-retry-no-new-commit before p valid

  exactRetryDurable : ∀ before p valid delivery →
    durable (attempt (R.commit before p) (originalRequest before p valid) delivery) ≡
    R.commit before p
  exactRetryDurable before p valid delivery rewrite exactRetryPlan before p valid
    with delivery
  ... | abortBeforeCommit = refl
  ... | commitDeliverReceipt = refl

  exactRetryReceipt : ∀ before p valid →
    observation (attempt (R.commit before p) (originalRequest before p valid) commitDeliverReceipt) ≡
    acknowledged (R.commit before p)
  exactRetryReceipt before p valid rewrite exactRetryPlan before p valid = refl

  changedSourceRefused : ∀ before r delivery → source r ≢ R.Cell.current before →
    attempt before r delivery ≡ outcome before refused
  changedSourceRefused before r delivery changed
    rewrite R.stale-source-refused before (owner r) (source r) (expected r)
      (payload r) (validTargets r) changed = refl
```
