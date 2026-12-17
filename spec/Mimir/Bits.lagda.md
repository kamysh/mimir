# How many bits belong to a stored value?

Preserve the declared width, including leading zeroes. The same number can occupy
one or several bytes. Its value alone cannot decide which representation belongs
in a record.

Keep exact size, sign and range where a stored value has a fixed representation.
Distinguish a checked application update from the underlying machine operation. A
revision that cannot be represented cannot authorize an update under a different
number.

**Example.** At the largest permitted revision, the next change must not wrap
around and look like the creation of a new observation. Return the range failure
while preserving the old record.

**Tradeoffs.** Wrapping arithmetic is inexpensive and useful inside bounded
encodings. At a public revision boundary it could reuse an existing identity.
Explicit range checks can reject an update and protect revision ordering.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Explicit fixed-width bit vectors bridge numeric wire bytes without Word8
-- foreign-function assumptions. Low bits come first, as in Radix.
module Mimir.Bits where

import Data.Fin as F
open import Data.Fin using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; fromℕ<-toℕ; toℕ-fromℕ<; toℕ-injective)
open import Data.Nat using (ℕ)
open import Data.Vec using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
import Mimir.Radix as Radix

pattern O = F.zero
pattern I = F.suc F.zero

Bit = Fin 2
Word : ℕ → Set
Word = Vec Bit

module Binary = Radix.Base 1

abstract
  pack : ∀ {width} → Word width → Fin (Binary.power width)
  pack word = fromℕ< (Binary.valueBound word)

  unpack : ∀ width → Fin (Binary.power width) → Word width
  unpack width number = Binary.Expansion.digits (Binary.encode width (toℕ number) (toℕ<n number))

  packValue : ∀ {width} (word : Word width) → toℕ (pack word) ≡ Binary.value word
  packValue word = toℕ-fromℕ< (Binary.valueBound word)

  unpackValue : ∀ width number → Binary.value (unpack width number) ≡ toℕ number
  unpackValue width number = Binary.decodeEncode width (toℕ number) (toℕ<n number)

  unpackPack : ∀ {width} (word : Word width) → unpack width (pack word) ≡ word
  unpackPack {width} word = Binary.valueInjective _ word (trans (unpackValue width (pack word)) (packValue word))

  packUnpack : ∀ width number → pack (unpack width number) ≡ number
  packUnpack width number = toℕ-injective
    (trans (packValue (unpack width number)) (unpackValue width number))

Byte = Fin 256

packByte : Word 8 → Byte
packByte = pack

unpackByte : Byte → Word 8
unpackByte = unpack 8
```
