# When can a counter be read without a sign?

Reject a negative count before using it as a size. Reinterpreting its bits could
turn it into a very large request.

An offset of minus one cannot be interpreted as an unsigned count.

Reinterpreting the bits would request a very large positive
offset.

A successful parse has to identify both the natural number and the limit under which
it fits. `UInt` packages the two. `Parser` returns a separate error for empty input,
an invalid digit or overflow. A function of this type can still reject a valid
spelling. Completeness of a particular implementation is a further question.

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
