# What makes an identifier unambiguous?

Treat an identifier as an opaque value. Matching just a visible prefix can
conflate unrelated observations.

Interpret a value using the declared type and position of its field. Distinguish
absence, an explicit empty value and malformed input when the contract
distinguishes them. Preserve the identity of every accepted reference. Reject an
unsupported shape before acting.

**Example.** Two first reviews share the same timestamp. Their canonical IDs
give a repeatable order.

**Tradeoffs.** Keeping the storage scan order avoids comparison but makes
pagination unstable.

## Formal specification

## How are simultaneous records ordered?

Compare canonical lowercase, hyphenated UUIDs in ascending order after
the business keys tie. Fixed punctuation and hexadecimal digits preserve
PostgreSQL byte order. For example, two first reviews in one clock tick
keep the same positions across adjacent pages. Physical row order costs
less to specify but can repeat a row or miss it when query plans change.
Pagination describes one fixed set. Restart the scan if that set changes.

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

  earlierID : UUID → UUID → Bool
  earlierID a b with a String.<? b
  ... | yes _ = true
  ... | no _ = false

member : UUID → List UUID → Bool
member id [] = false
member id (other ∷ rest) with id ≟UUID other
... | yes _ = true
... | no _ = member id rest
```
