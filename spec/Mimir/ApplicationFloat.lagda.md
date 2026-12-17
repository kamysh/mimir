# When may a validated number enter a calculation?

Interpret an accepted input once at the boundary. Converting the same confidence
independently on each path could produce two different admission decisions.

Separate admissible observations and probability ranges from the numerical
operations supplied by dependencies. An estimate describes uncertainty. Keep the
distinction between a calculation on ideal values and a reported machine value. No
numerical identity alone authorizes a change to an observation.

**Example.** A provider supplies an infinite confidence for a proposed belief.
Reject the value at admission. Clamping it to certainty would invent stronger
evidence than the source supplied.

**Tradeoffs.** Converting every input to the nearest permitted value keeps an
operation moving but conceals bad data. Explicit refusal requires correction and
keeps the meaning of accepted scores intact.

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
