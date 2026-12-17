# What does the database promise on commit?

Distinguish transaction refusal from a missing reply. Starting another
transaction is safe only under the recovery assumptions for the failed operation.

If the database rejects a transaction containing two writes,
neither write becomes visible.

Separate commits release resources sooner but permit a reader to
see only the first write.

A transaction replacing three links has four possible partial counts but only two
admissible complete outcomes. The `Atomic` constructors identify the entire proposed
state on commit and the entire prior state on abort. `invariantPreserved` requires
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

-- Completed observations only: this interface neither guarantees that an
-- operation terminates nor supplies Mimir's statements, locks, or write set.
-- A concrete adapter must relate its completed calls to these observations.
record Contract (State : Set) : Set₁ where
  field
    Completion : Set
    before proposed published : Completion → State
    receipt : Completion → Receipt
    atomicity : ∀ event → Atomic (before event) (proposed event) (receipt event) (published event)

-- Application invariants hold for both a commit and an unsuccessful attempt.
invariantPreserved : ∀ {State : Set} (Invariant : State → Set)
  {before proposed observed actual} → Atomic before proposed observed actual →
  Invariant before → Invariant proposed → Invariant actual
invariantPreserved Invariant committedAll old new = new
invariantPreserved Invariant abortedNone old new = old
```
