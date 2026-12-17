# Which numerical values can cross the boundary?

Keep the value supplied to admission distinct from later computations. A valid
input says nothing about whether a derived score is usable.

Two finite inputs can overflow when multiplied. The product needs
its own check.

Carrying the input guarantee forward removes a check but admits
an unusable result.

The operation here changes the sign while preserving the magnitude of a finite
value. Zero is the useful edge case. Arithmetic equality on rationals alone would
erase its sign. `signedZero` keeps that bit explicit. `negate` separately handles
infinity and leaves the NaN case outside ordinary magnitude arithmetic.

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
