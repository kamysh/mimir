# What does the database promise on commit?

Distinguish transaction refusal from a missing reply. Starting another
transaction is safe only under the recovery assumptions for the failed operation.

If the database rejects a transaction containing two writes,
neither write becomes visible.

Separate commits release resources sooner but permit a reader to
see only the first write.

A transaction replacing three links has four possible partial counts but only two
admissible complete outcomes. The `Atomic` constructors identify the entire proposed
state on commit and the entire prior state on abort. `Completion` takes the application plan as a
parameter. A receipt for a different write set cannot serve as evidence
for this request. For example a retry of an existing review must leave
the journal unchanged even if a second insertion would be atomic.
Allowing an adapter to supply a separate proposal would require every
caller to prove that equality again. `invariantPreserved` requires
the invariant on both possibilities. Atomicity alone could just as easily publish an
invalid proposal. A disconnected caller must establish which receipt applies before
using the result.

```agda
{-# OPTIONS --safe #-}
-- The client receives the result of every committed transaction. State is
-- the publication view at the commit boundary.
module Mimir.DatabaseTransaction where

data Receipt : Set where
  committed aborted : Receipt

data Atomic {State : Set} (before proposed : State) : Receipt → State → Set where
  committedAll : Atomic before proposed committed proposed
  abortedNone : Atomic before proposed aborted before

-- The application fixes the proposal from the prior state and request.
record Completion {State : Set} (plan : State → State) : Set where
  field
    before published : State
    receipt : Receipt
    atomicity : Atomic before (plan before) receipt published

-- Application invariants hold for both a commit and an unsuccessful attempt.
invariantPreserved : ∀ {State : Set} (Invariant : State → Set)
  {before proposed observed actual} → Atomic before proposed observed actual →
  Invariant before → Invariant proposed → Invariant actual
invariantPreserved Invariant committedAll old new = new
invariantPreserved Invariant abortedNone old new = old
```
