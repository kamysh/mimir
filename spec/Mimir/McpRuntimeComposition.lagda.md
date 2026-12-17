# Who must finish a request after admission?

Associate each accepted exchange with its own completion. Finishing the last
request first cannot discharge another request still awaiting storage.

Keep message boundaries intact across partial reads and writes. Associate each
response with its request. A notification supplies no request result. Stop
accepting work on closure and settle previously admitted work under the shutdown
policy. Delivery failure alone cannot establish the outcome of a write.

**Example.** A client receives half a response and then a notice for a different
request. It cannot treat either as confirmation. It must obtain the complete
matching response or recover the actual outcome.

**Tradeoffs.** Assuming one read per message is simpler but fails when a stream
splits a record. Explicit framing and matching require buffering and protect
against attributing a reply to the wrong operation.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Request-loop composition: a complete exchange requires concrete application
-- executions, and no held or fresh request is processed before the running
-- exchange's response is delivered. Input EOF drains accepted exchanges;
-- cancellation requires owned cleanup. Database loss preserves transport and
-- any buffered input. Tool admission owns restoration on the next exchange.
module Mimir.McpRuntimeComposition where

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_; map)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text)
import Mimir.ApplicationProtocol as Application
import Mimir.ApplicationStore as Store
import Mimir.PublicEncoding as Encoding
import Mimir.StandardLibrary as Conversion
import Mimir.McpRuntime as Runtime
import Mimir.McpExchange as Exchange
import Mimir.McpEnvelope as Envelope
import Mimir.McpApplicationComposition as Composition
import Mimir.ReadLine as Lines
import Mimir.StructuredValue as JSON

module Run (environment : Application.Environment) (format : Encoding.Formatting)
  (conversion : Conversion.Contract) where
  module R = Runtime conversion
  module C = Composition.Compose environment format conversion

  module WithDiagnostic (render : C.H.Diagnostic → Text)
    (serializedBytes : JSON.Value → ℕ) where
    module Bound = C.WithDiagnostic render serializedBytes

    -- The transport can accept tool discovery before any database attempt.
    initialDatabase : Composition.Database
    initialDatabase = Composition.disconnected

    data Open : R.State → Set where
      reading : Open R.reading
      executing : ∀ identity inputState held program → Open (R.executing identity inputState held program)

    -- Control events cannot stand in for application execution or response
    -- delivery. The cleanup event is the external resource-release receipt.
    data Control : R.Event → Set where
      inputEnded : Control R.ended
      replyLost : Control R.lostReply
      cancelled : ∀ identity → Control (R.cancel identity)
      released : ∀ program → Control (R.released program tt)
      buffered : ∀ input wholeLine → Control (R.read input wholeLine)
      readFailed : ∀ message → Control (R.readError message)

    data Event : Set where
      read : ∀ input → Lines.Scanned.remainder (Lines.scan input) ≡ [] → Event
      readError : Text → Event
      databaseLost : Event
      exchange : List Bound.Event → Exchange.Outcome → Event
      control : ∀ event → Control event → Event

    data Step : R.State → Composition.Database → Store.World → Event →
      R.State → Composition.Database → Store.World → Set where
      received : ∀ {database} input wholeLine after store →
        R.Step R.reading (R.read input wholeLine) after →
        Step R.reading database store (read input wholeLine) after database store
      failedRead : ∀ {database} message store →
        Step R.reading database store (readError message) (R.exited (R.readFailure message)) database store
      lost : ∀ {state store} → Open state →
        Step state Composition.connected store databaseLost state Composition.disconnected store
      controlled : ∀ {before after database store event} (permitted : Control event) →
        R.Step before event after →
        Step before database store (control event permitted) after database store
      exchanged : ∀ {identity inputState held program database before events final after result} →
        Bound.Runs database program before events final after result →
        Step (R.executing identity inputState held program) database before (exchange events result) (R.finish inputState held result) final after

    data Trace : R.State → Composition.Database → Store.World → List Event →
      R.State → Composition.Database → Store.World → Set where
      empty : ∀ {state database store} → Trace state database store [] state database store
      more : ∀ {before database store event middle nextDatabase nextStore events after finalDatabase finalStore} →
        Step before database store event middle nextDatabase nextStore →
        Trace middle nextDatabase nextStore events after finalDatabase finalStore →
        Trace before database store (event ∷ events) after finalDatabase finalStore

    lossPreservesSession : ∀ {before database store after final finalStore} →
      Step before database store databaseLost after final finalStore →
      after ≡ before × final ≡ Composition.disconnected × finalStore ≡ store
    lossPreservesSession (lost openState) = refl , refl , refl

    -- A connection restored for an admitted exchange resumes the original
    -- transport loop, including its ordinary handling of held input.
    restoredExchange : ∀ {inputState held before middle identityValue name args applicationEvents applicationResult completed reply} →
      (valid : Envelope.Supported identityValue) → C.H.Handled identityValue name args before applicationEvents applicationResult middle →
      Bound.Completed name applicationResult completed reply →
      Σ (List Bound.Event) (λ events →
        Step (R.executing (Envelope.Identity.value identityValue) inputState held (Exchange.dispatch identityValue valid (Envelope.callTool name args)))
          Composition.disconnected before
          (exchange (Bound.tool identityValue name args applicationEvents reply ∷ events) Exchange.nextLine)
          (R.finish inputState held Exchange.nextLine) completed middle)
    restoredExchange valid handled completed with Bound.restoredRequestRuns valid handled completed
    ... | events , ran = events , exchanged ran

    exchangeTransport : ∀ {database program before events final after result} →
      Bound.Runs database program before events final after result →
      Exchange.Runs program (map Bound.outer events) result
    exchangeTransport = Bound.transportPreserved
```
