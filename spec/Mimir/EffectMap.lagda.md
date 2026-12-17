# Can formatting a result change the operation?

Formatting a successful result changes what the caller sees. It must preserve the
requests already made and cannot acquire another database write.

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
-- A pure result transformation neither adds nor removes protocol events.
module Mimir.EffectMap where

open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Mimir.Effects as Effects

module Protocol (Effect : Set) (Reply : Effect → Set) where
  open Effects.Protocol Effect Reply

  map : ∀ {A B} → (A → B) → Script A → Script B
  map change program = program >>= λ value → done (change value)

  forward : ∀ {A B} (change : A → B) {program events value} →
    Runs program events value → Runs (map change program) events (change value)
  forward change (returned result) = returned (change result)
  forward change (replied effect continuation reply execution) =
    replied effect (λ response → map change (continuation response)) reply (forward change execution)

  backward : ∀ {A B} (change : A → B) (program : Script A) {events output} →
    Runs (map change program) events output →
    Σ A (λ value → Runs program events value × change value ≡ output)
  backward change (done value) (returned _) = value , returned value , refl
  backward change (ask effect continuation) (replied _ _ reply execution)
    with backward change (continuation reply) execution
  ... | value , original , exact = value , replied effect continuation reply original , exact
```
