# How can a procedure stay within its permitted effects?

Restrict every branch of a sequence. A permitted read followed by a conditional
delete still requires delete authority on the branch that performs it.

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
-- Closed effect sets compose through bind and apply to finite prefixes as
-- well as completed executions. No claim is made about an unreturned reply.
module Mimir.EffectRestriction where

open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product using (proj₁)
import Mimir.Effects as Effects

module Restricted (Effect : Set) (Reply : Effect → Set) (Allowed : Effect → Set) where
  module E = Effects.Protocol Effect Reply
  open E

  data Uses {A : Set} : Script A → Set where
    returned : ∀ value → Uses (done value)
    requested : ∀ effect continuation → Allowed effect →
      (∀ reply → Uses (continuation reply)) → Uses (ask effect continuation)

  bindUses : ∀ {A B} {program : Script A} {next : A → Script B} →
    Uses program → (∀ value → Uses (next value)) → Uses (program >>= next)
  bindUses (returned value) next = next value
  bindUses (requested effect continuation allowed rest) next =
    requested effect _ allowed (λ reply → bindUses (rest reply) next)

  runUses : ∀ {A} {program : Script A} {events result} →
    Uses program → Runs program events result → All (λ event → Allowed (proj₁ event)) events
  runUses (returned _) (returned _) = []
  runUses (requested _ _ allowed rest) (replied _ _ reply run) =
    allowed ∷ runUses (rest reply) run

  prefixUses : ∀ {A} {program residual : Script A} {events} →
    Uses program → Prefix program events residual → All (λ event → Allowed (proj₁ event)) events
  prefixUses permitted (stopped _) = []
  prefixUses (requested _ _ allowed rest) (replied _ _ reply prefix) =
    allowed ∷ prefixUses (rest reply) prefix
```
