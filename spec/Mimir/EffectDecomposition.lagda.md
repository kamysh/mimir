# Where can a sequence be divided?

Locate the boundary between the first action and the action it selected. A
failure in the second must not be attributed to a first action that already
succeeded.

Separate a decision from requests to the outside world. Each request determines
which answers are meaningful and what may happen next. Replacing an abstract step
with a more detailed procedure must preserve its result, ordering and allowed
effects.

**Example.** A read returns an error before a proposed publication. Formatting
that error must not run the publication or request a second read. A successful
read still permits the remaining checks.

**Tradeoffs.** Describing only the final value is shorter and sufficient for a
pure calculation. It misses extra writes and abandoned resources. Recording each
interaction makes sequencing inspectable at the cost of a larger description.

## Formal specification

```agda
{-# OPTIONS --safe #-}
module Mimir.EffectDecomposition where

open import Data.List using (List; []; _∷_; _++_)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
import Mimir.Effects as Effects

module Decompose (Effect : Set) (Reply : Effect → Set) where
  module E = Effects.Protocol Effect Reply
  open E

  Split : ∀ {A B} → Script A → (A → Script B) → List Event → B → Set
  Split {A} program next events result =
    Σ A λ value → Σ (List Event) λ before → Σ (List Event) λ after →
      Runs program before value × Runs (next value) after result × events ≡ before ++ after

  splitRun : ∀ {A B} (program : Script A) (next : A → Script B) {events result} →
    Runs (program >>= next) events result → Split program next events result
  splitRun (done value) next {events} run = value , [] , events , returned value , run , refl
  splitRun (ask effect continuation) next (replied _ _ reply rest)
    with splitRun (continuation reply) next rest
  ... | value , before , after , firstRun , secondRun , exact =
    value , (effect , reply) ∷ before , after , replied effect continuation reply firstRun ,
      secondRun , cong ((effect , reply) ∷_) exact
```
