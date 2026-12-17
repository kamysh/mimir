# How is an omitted retention limit interpreted?

Absence of a cap allows any size. A configured zero allows only an empty value.
Conflating these would retain information the operator chose to exclude.

An omitted limit permits a one-byte entry. A zero limit does not.

Using zero for unlimited saves a setting but removes the ability
to request empty retention.

For a diagnostic of length zero a supplied maximum of zero is satisfied. A nonempty
diagnostic fails that same check. An absent maximum imposes no such bound. `Within`
encodes this difference and `check` decides the proposition. The caller chooses what
is being measured. No permission to truncate a review request follows from this
helper.

```agda
{-# OPTIONS --safe #-}
-- Storage caps apply to retained diagnostics, never complete task state.
module Mimir.OptionalLimit where
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≤_; _≤?_)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (Dec; yes)
Within : Maybe ℕ → ℕ → Set
Within nothing size = ⊤
Within (just maximum) size = size ≤ maximum
check : ∀ limit size → Dec (Within limit size)
check nothing size = yes tt
check (just maximum) size = size ≤? maximum
```
