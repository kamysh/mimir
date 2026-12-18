# What must survive a decoding failure?

Preserve the parsing stage of a failure. A malformed input from the provider and
a failure to encode a local report call for different corrections.

The provider returns an incomplete object. Identify the reply
decoder as the failing stage.

A generic error is shorter but could send the operator to edit
valid local files.

When a parser rejects a record, an operator needs the stage that supplied the bytes.
Both a rejected parse and a library panic produce a revision error with a structured
source failure. Follow `convert` into `read` and `text` to find the precise library
boundary. A successful conversion supplies a structured value. The record decoder
still decides whether that value describes a usable judge record.

```agda
{-# OPTIONS --safe #-}
-- Mimir chooses the error stage and preserves the complete private source. The
-- supplied library performs complete JSON parsing and text encoding.
import Mimir.StandardLibrary
module Mimir.JudgeJSON (conversion : Mimir.StandardLibrary.Contract) where

open import Data.List using (List)
open import Data.Maybe using (just)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Mimir.Text using (Text)
open import Mimir.Bits using (Byte)
import Mimir.StandardLibrary as Library
import Mimir.StructuredValue as Value
import Mimir.SourceFailure as Source
import Mimir.JudgeRevision as Revision

convert : Text → List Byte → Library.JSONResult → Revision.Error ⊎ Value.Value
convert stage input (Library.parsed value) = inj₂ value
convert stage input (Library.rejected error) = inj₁ (Revision.error (Source.display source) (just source))
  where source = Source.Current.json conversion stage input error
convert stage input (Library.panicked message) = inj₁ (Revision.error (Source.display source) (just source))
  where source = Source.Current.input conversion stage input message

read : Text → List Byte → Revision.Error ⊎ Value.Value
read stage input = convert stage input (Library.Contract.jsonValue conversion input)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

successUsesInput : ∀ stage input value → read stage input ≡ inj₂ value →
  Library.Contract.jsonValue conversion input ≡ Library.parsed value
successUsesInput stage input value proof with Library.Contract.jsonValue conversion input | proof
... | Library.rejected _ | ()
... | Library.panicked _ | ()
... | Library.parsed _ | refl = refl

text : Text → Text → Revision.Error ⊎ Value.Value
text stage source = read stage (Library.Contract.encodeUTF8 conversion source)
```
