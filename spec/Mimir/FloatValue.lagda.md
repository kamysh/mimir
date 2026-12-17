# Which numerical values can cross the boundary?

Keep the value supplied to admission distinct from later computations. A valid
input says nothing about whether a derived score is usable.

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
-- Value boundary only: no floating arithmetic, rounding, quantization or
-- formatter implementation. Finite values reuse the numeric input domain.
module Mimir.FloatValue where

open import Data.Fin using (#_)
open import Data.Nat using (s≤s; z≤n)
import Mimir.Binary64 as B

Magnitude = B.FiniteNumber

data Number : Set where
  finite : B.Sign → Magnitude → Number
  infinity : B.Sign → Number
  nan : Number

finiteValue : B.Sign → Magnitude → B.FiniteNumber
finiteValue sign amount = B.finiteNumber
  (record (B.FiniteNumber.word amount) { sign = sign }) (B.FiniteNumber.finite amount)

opposite : B.Sign → B.Sign
opposite B.positive = B.negative
opposite B.negative = B.positive

negate : Number → Number
negate (finite sign amount) = finite (opposite sign) amount
negate (infinity sign) = infinity (opposite sign)
negate nan = nan

signedZero : B.Sign → Number
signedZero sign = finite sign (B.finiteNumber (B.bits sign (# 0) (# 0)) (s≤s z≤n))
```
