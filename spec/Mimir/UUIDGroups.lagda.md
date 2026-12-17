# What makes an identifier unambiguous?

Treat an identifier as an opaque value. Matching just a visible prefix can
conflate unrelated observations.

Interpret a value using the declared type and position of its field. Distinguish
absence, an explicit empty value and malformed input when the contract
distinguishes them. Preserve the identity of every accepted reference. Reject an
unsupported shape before acting.

**Example.** A list of references arrives as one string. Guessing a separator
could produce a different set of targets. Return the field error so the sender can
provide an actual list.

**Tradeoffs.** Coercing values lets more clients appear to succeed but creates
ambiguous requests. Explicit decoding requires a correction on mismatch and
preserves the caller’s intended operation.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- UUIDs are opaque outside this module; clients can only compare them.
module Mimir.UUIDGroups where

open import Data.List using (List; []; _∷_)
open import Data.Bool using (Bool; true; false)
import Data.String as String
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_)

abstract
  UUID : Set
  UUID = String.String

  _≟UUID_ : (a b : UUID) → Dec (a ≡ b)
  _≟UUID_ = String._≟_

member : UUID → List UUID → Bool
member id [] = false
member id (other ∷ rest) with id ≟UUID other
... | yes _ = true
... | no _ = member id rest
```
