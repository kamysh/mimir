# When may a validated number enter a calculation?

Interpret an accepted input once at the boundary. Converting the same confidence
independently on each path could produce two different admission decisions.

Separate admissible observations and probability ranges from the numerical
operations supplied by dependencies. An estimate describes uncertainty. Keep the
distinction between a calculation on ideal values and a reported machine value. No
numerical identity alone authorizes a change to an observation.

**Example.** A confidence of one half enters both calculations through the same
conversion.

**Tradeoffs.** Independent conversions are easy to add but can disagree near a
rounding boundary.

## Formal specification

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
