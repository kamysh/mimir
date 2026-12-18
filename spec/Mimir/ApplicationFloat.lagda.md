# When may a validated number enter a calculation?

Interpret an accepted input once at the boundary. Converting the same confidence
independently on each path could produce two different admission decisions.

A confidence of one half enters both calculations through the same
conversion.

Independent conversions are easy to add but can disagree near a
rounding boundary.

A finite input arrives as a signed binary word. Evaluating the unsigned magnitude
first and applying the stored sign separately keeps the sign decision visible even
at zero. `number` returns no floating value on the nonfinite branch. This adapter
describes how an admitted word enters the application. It supplies no general
rounding guarantee for subsequent arithmetic.

```agda
{-# OPTIONS --safe #-}
-- Connect validated application inputs to standard numeric operations.
-- This is a carrier adapter, not an implementation of floating arithmetic.
module Mimir.ApplicationFloat where

open import Data.Float.Base using (Float; fromRatio; -_)
open import Data.Rational.Base using (ℚ; ↥_; ↧_)
open import Data.Maybe using (Maybe; just; nothing)
import Mimir.Binary64 as Binary

rational : ℚ → Float
rational q = fromRatio (↥ q) (↧ q)

signed : Binary.Sign → Float → Float
signed Binary.positive x = x
signed Binary.negative x = - x

finite : Binary.FiniteNumber → Float
finite n = signed (Binary.Word.sign (Binary.FiniteNumber.word n))
  (rational (Binary.unsignedValue (Binary.FiniteNumber.word n)))

number : Binary.Number → Maybe Float
number (Binary.finite n) = just (finite n)
number (Binary.nonfinite word proof) = nothing
```
