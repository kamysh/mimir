# How are local status and incident results related?

Relate the incident and status to the same completed attempt. A status from an
older run cannot justify clearing the current incident.

Record the affected source and what could resolve its obstruction. Keep repeated
observations of the same episode together. A new question has its own identity.
Reconcile recorded progress against the affected work before announcing recovery.
Report local recording failures separately from the review outcome.

**Example.** A service recovers while one observation still awaits an answer.
Close the service incident after verifying recovery. Keep the unanswered question
visible until that question is resolved.

**Tradeoffs.** One global failure flag is easy to display but clears unrelated
problems on the first success. Per-incident tracking costs more state and
preserves responsibility for each unresolved action.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Finalization relates incident and status outcomes to the judge workflow.
-- Notification delivery is an external operation.
module Mimir.JudgeFinalizationComposition where

open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Sum using (_⊎_; inj₂)
open import Data.Unit using (⊤)
open import Mimir.Text using (Text)
import Mimir.PublicEncoding as Encoding
import Mimir.JudgeHost as Host
import Mimir.JudgeFinalization as Finalization
import Mimir.JudgeStateOperations as State
open import Relation.Binary.PropositionalEquality using (_≡_)

module Bound (format : Encoding.Formatting) where

  Receipt : (effect : Finalization.Effect) → Finalization.Reply effect → Set
  Receipt Finalization.clock reply = ⊤
  Receipt (Finalization.reportProblem remedy) reply = Host.Recorded format (Host.prerequisite remedy)
  Receipt (Finalization.recordIncident report confirmation) reply = State.IncidentExecution report confirmation reply
  Receipt (Finalization.writeStatus report) reply = ⊤
  Receipt Finalization.deliveryStatus reply = ⊤

  data Runs {A : Set} : Finalization.E.Script A → List Finalization.E.Event → A → Set where
    returned : ∀ value → Runs (Finalization.E.done value) [] value
    replied : ∀ effect continuation reply events value → Receipt effect reply →
      Runs (continuation reply) events value →
      Runs (Finalization.E.ask effect continuation) ((effect , reply) ∷ events) value
```
