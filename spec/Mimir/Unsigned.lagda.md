# When can a counter be read without a sign?

Reject a negative count before using it as a size. Reinterpreting its bits could
turn it into a very large request.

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
-- The standard integer parser supplies success or failure. Mimir selects the
-- destination bound (for example 65535 for a port); it does not implement or
-- prove the parser digit loop, signs, overflow algorithm or error display.
module Mimir.Unsigned where

open import Data.Nat using (ℕ; _≤_)
open import Data.Sum using (_⊎_)
open import Mimir.Text using (Text)

record UInt (maximum : ℕ) : Set where
  constructor uint
  field number : ℕ; bounded : number ≤ maximum

data Error : Set where empty invalidDigit overflow : Error

record Parser : Set where
  field parse : (maximum : ℕ) → Text → Error ⊎ UInt maximum
open Parser public
```
