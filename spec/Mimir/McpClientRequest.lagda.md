# How does a client recognize its own answer?

Match the response to its request identifier. Another request’s error must not
terminate the current call.

The waiting request has ID 12. A response for 13 cannot settle it.

Accepting the next response needs less state but can assign the
wrong result.

A request expecting one response may receive any number of notifications first. A
single write followed by a single read would mistake the first notification for the
result. `Pending` fixes the expected identifier while its state records how many
notices have passed.

```agda
{-# OPTIONS --safe #-}
-- One client request with a string ID. No failure retries a write blindly.
-- The readLine effect is
-- refined separately into an unbounded byte-framing state machine.
import Mimir.StandardLibrary
module Mimir.McpClientRequest (library : Mimir.StandardLibrary.Contract) where

open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text)
open import Mimir.Validation using (Fault)
import Mimir.StructuredValue as V
import Mimir.McpClientWire as WireDependency
private
  module Wire = WireDependency library
import Mimir.RpcReply as RPC
import Mimir.Bits as Bits
import Mimir.Effects as Effects

module R = Wire.Replies

data Effect : Set where
  send : Text → Text → V.Value → Effect
  readLine : Effect

Reply : Effect → Set
Reply (send id method params) = Fault ⊎ ⊤
Reply readLine = Fault ⊎ List Bits.Byte

module E = Effects.Protocol Effect Reply
module Count = E.Counting (λ _ → 1)

data Outcome : Set where
  transportFailure syntaxFailure : Fault → Outcome
  protocolFailure : RPC.Failure → Outcome
  applicationFailure success : V.Value → Outcome

module Pending (expected : Text) where
  data State : Set where
    sending : Text → V.Value → State
    waiting : ℕ → State
    finished : Outcome → State

```

Separate failure to read a line from failure to decode it. Only the latter has bytes
to inspect. Once the reply decodes, protocol failure and rejection by the
application also carry different remedies.

| State | Input | New state |
| --- | --- | --- |
| Sending | Send fault | Finished with transport failure |
| Sending | Send accepted | Waiting with zero notices |
| Waiting | Notification | Waiting with advanced count |
| Waiting | Matched result or rejection | Finished with the corresponding outcome |

```agda
  afterLine : ℕ → Reply readLine → State
  afterLine notices (inj₁ failure) = finished (transportFailure failure)
  afterLine notices (inj₂ bytes) with Wire.line bytes
  ... | inj₁ failure = finished (syntaxFailure failure)
  ... | inj₂ raw with Wire.receive expected notices raw
  ...   | R.failed failure = finished (protocolFailure failure)
  ...   | R.rejected failure = finished (applicationFailure failure)
  ...   | R.succeeded value = finished (success value)
  ...   | R.notification next = waiting next

  afterSend : Reply (send expected [] V.null) → State
  afterSend (inj₁ failure) = finished (transportFailure failure)
  afterSend (inj₂ tt) = waiting 0

  data Step : Set where
    external : (effect : Effect) → (Reply effect → State) → Step
    stopped : Outcome → Step

  next : State → Step
  next (sending method params) = external (send expected method params) afterSend
  next (waiting notices) = external readLine (afterLine notices)
  next (finished result) = stopped result

  data Runs : State → List E.Event → Outcome → Set where
    returned : ∀ outcome → Runs (finished outcome) [] outcome
    replied : ∀ {state effect continuation events outcome} → next state ≡ external effect continuation →
      (reply : Reply effect) → Runs (continuation reply) events outcome →
      Runs state ((effect , reply) ∷ events) outcome

  -- Cancellation retains a real unfinished request cursor, including a send
  -- that may already have reached the service. It invents no reply or rollback.
  data Prefix : State → List E.Event → State → Set where
    stopped : ∀ state → Prefix state [] state
    replied : ∀ {state effect continuation events after} → next state ≡ external effect continuation →
      (reply : Reply effect) → Prefix (continuation reply) events after →
      Prefix state ((effect , reply) ∷ events) after

  start : Text → V.Value → State
  start = sending

```

There is no useful reason to consume another response after a failed send in this
exchange. The terminal result prevents a read intended for this request from
accidentally consuming a line intended for the next one.

```agda
  failedSendStops : ∀ failure → afterSend (inj₁ failure) ≡ finished (transportFailure failure)
  failedSendStops failure = refl
```
