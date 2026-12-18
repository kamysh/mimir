# Which operations must share a lock?

Conflicting publications must use the same lock. Two different locks for a review
and its correction permit both writers to read the same prior revision.

A review and its correction must contend for the same lock when
they replace the same decision.

Separate locks permit more simultaneous work but let both
operations rely on an outdated revision.

The unit of ownership is a top-level transaction on the selected database.
Every learning writer uses key `671942183`. The migration session lock
uses a different key and cannot authorize a learning read. A successful
acquisition advances `opened` to `held` on the same transaction. A refusal
leaves only cleanup. Commit and rollback both consume ownership.

A separate predicate saying that a lock exists would be too weak. In
`LearningTransaction.Allowed` the input to each protected action must
be the held state. `owner` projects that state onto the one lock slot
for this database and key. `exclusive` explains why the slot cannot
authorize two handles at once. PostgreSQL supplies the real shared
slot and successful acquisition receipts. This rule constrains the
application's use of those receipts.

```agda
{-# OPTIONS --safe #-}
module Mimir.DatabaseAdvisoryLock where

open import Data.Nat using (ℕ)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)

learningKey : ℕ
learningKey = 671942183

module For (database key : ℕ) where
  data Scope : Set where
    outside finished : Scope
    opened held : ℕ → Scope

  owner : Scope → Maybe ℕ
  owner (held tx) = just tx
  owner _ = nothing

  exclusive : ∀ scope first second → owner scope ≡ just first →
    owner scope ≡ just second → first ≡ second
  exclusive scope first second a b with trans (sym a) b
  ... | refl = refl
```
