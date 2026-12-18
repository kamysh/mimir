# What behavior is supplied by external libraries?

Mimir trusts the standard library to implement JSON, TOML, UTF-8,
UUID and number conversion and the configured URL and TLS libraries
to parse their own formats. The application chooses the input, calls
the named operation and handles the result. For example the hook
decodes its actual input once, and the search limit measures the compact
JSON bytes. A second guessed payload or an unrelated size could change
whether the same request succeeds. The application needs no reproduction
of a formatter or proof about its internal algorithm.

At this boundary the application asks a library to parse, encode or format data. A
syntax error and a schema error call for different repairs. A panic is a third
outcome that should not be reported as a user typo. `JSONResult` and `ReadResult`
expose these distinctions. The fields of `Contract` are assumptions about the
library interface. Checking this module cannot certify an external parser.

```agda
{-# OPTIONS --safe #-}
-- Supplied library operations, not implementations or proofs of Rust/Serde,
-- Unicode codecs, UUID formatting or SHA-256. No instance is assumed here.
-- Mimir's rules concern the supplied results and their use by the application.
module Mimir.StandardLibrary where

open import Data.Fin using (Fin)
open import Data.List using (List)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Mimir.Text using (Text)
open import Mimir.Bits using (Byte)
open import Mimir.Binary64 using (power)
import Mimir.FloatValue as Float
import Mimir.StructuredValue as Value
import Mimir.UUIDGroups as UUID
import Mimir.Validation as Validation

record JSONError : Set where
  constructor jsonError
  field message : Text; line column : ℕ

data JSONResult : Set where
  parsed : Value.Value → JSONResult
  rejected : JSONError → JSONResult
  panicked : Text → JSONResult

-- Typed deserialization is a library boundary too. Its token view belongs
-- to that schema's visitor: unknown values need not be materialized as a
-- generic serde_json::Value. A success must retain Mimir's field-decoding
-- equation. There is no locally constructed library implementation.
data ReadResult {A : Set} (decode : Value.Value → Validation.Fault ⊎ A) : Set where
  decoded : ∀ raw value → decode raw ≡ inj₂ value → ReadResult decode
  syntaxError : JSONError → ReadResult decode
  schemaError : Validation.Fault → ReadResult decode
  decodePanicked : Text → ReadResult decode

record Contract : Set₁ where
  field
    cast : Fin (power 64) → Float.Number
    -- Generic Value parsing uses library object normalization.
    jsonValue : List Byte → JSONResult
    readTyped : ∀ {A : Set} (decode : Value.Value → Validation.Fault ⊎ A) → List Byte → ReadResult decode
    compactJSON : Value.Value → List Byte
    prettyJSON : Value.Value → Text ⊎ List Byte
    decodeUTF8 : List Byte → Text ⊎ Text
    encodeUTF8 : Text → List Byte
    lossyUTF8 : List Byte → Text
    parseUUID : Text → Maybe UUID.UUID
    formatUUID : UUID.UUID → Text

readRecord : ∀ {A : Set} (library : Contract) (decode : Value.Value → Validation.Fault ⊎ A) →
  List Byte → ReadResult decode
readRecord library decode input = Contract.readTyped library decode input
```
