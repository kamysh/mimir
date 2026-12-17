# Which supplied identifiers can be parsed?

Parse a supplied identifier before looking up the record. A malformed identifier
needs correction. A valid identifier with no record is a different outcome.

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
-- Mimir accepts UUID-valued string fields through the supplied UUID library.
-- UUIDs remain abstract; parsing is an external library operation.
import Mimir.StandardLibrary
module Mimir.UUIDSchema (library : Mimir.StandardLibrary.Contract) where

open import Data.List using ([])
open import Data.Maybe using (just; nothing)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Mimir.Validation using (Fault; fault; malformedInput)
import Mimir.StructuredValue as V
import Mimir.StandardLibrary as Library
import Mimir.UUIDGroups as UUID

decode : V.Value → Fault ⊎ UUID.UUID
decode (V.string text) with Library.Contract.parseUUID library text
... | nothing = inj₁ (fault [] malformedInput "invalid UUID")
... | just value = inj₂ value
decode _ = inj₁ (fault [] malformedInput "expected a UUID string")
```
