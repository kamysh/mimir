# Where can a sequence be divided?

Locate the boundary between the first action and the action it selected. A
failure in the second must not be attributed to a first action that already
succeeded.

Split a read followed by a write at the reply to the read. The
write receives that very result.

Splitting by event count is simple but can assign a reply to the
wrong request.

A continuation can depend on the actual response to the first request. Splitting a
trace after a fixed number of events would be wrong when that request takes an extra
branch. `Split` names the intermediate result and the evidence on both sides.
`splitRun` extracts that evidence from execution of the combined script.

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
