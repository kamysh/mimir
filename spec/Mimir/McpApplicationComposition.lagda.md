# How an MCP tool call becomes an application operation

An MCP client sends a tool name and arguments. The exchange layer owns the
request identity and the response delivery. The application handler decides
which operation the request denotes, whether its arguments are valid, and
what result the operation produces. This module connects those layers.

That connection matters because a well-formed exchange alone can carry an
arbitrary tool reply. Here a tool event carries evidence that the concrete
handler processed the same identity, name, and arguments. The resulting reply
is tied to that handler's result. Response delivery is the external effect at
this boundary.

[Exchange protocol](McpExchange.lagda.md) · [Typed tool handler](McpToolExecution.lagda.md) · [Application protocol](ApplicationProtocol.lagda.md)

A document hit would push the serialized result over one MiB.
Return guidance to narrow the query.

Truncating the response might break JSON or hide matching
passages.

If a deletion has no ID, the only effect is delivery of the refusal.
The database may already be connected or disconnected. Neither that state
nor any stored data changes. Checking only after opening the database
would simplify the handler but make a protocol error depend on availability.

Treat a tool request as a proposed application action. Connection reuse can save
startup work, but a cached session cannot turn a rejected request into an authorized
one. `Database` and `Admission` make the session choice explicit before the
application is allowed to run.

```agda
{-# OPTIONS --safe #-}
-- Server transport composed with the concrete application handler. Ordinary
-- exchange traces alone allowed arbitrary handleTool replies; this relation
-- requires the actual typed operation trace at every such boundary.
module Mimir.McpApplicationComposition where

open import Data.Bool using (Bool; false; true)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Nat using (ℕ; _≤_; _≤?_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Data.String using (toList)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)
import Mimir.McpExchange as Exchange
import Mimir.McpEnvelope as Envelope
import Mimir.McpToolExecution as Handler
import Mimir.StructuredValue as JSON
import Mimir.StructuredValue as Schema
import Mimir.ApplicationProtocol as Application
import Mimir.GraphMutationProtocol as Mutation
import Mimir.BeliefEmbedding as BeliefEmbedding
import Mimir.DocumentQuery as DocumentQuery
import Mimir.ApplicationStore as Store
import Mimir.PublicEncoding as Encoding
open import Data.Maybe using (just)
import Mimir.PublicRequest as Public
import Mimir.ToolCatalog as Catalog
import Mimir.StandardLibrary as Conversion
import Mimir.Validation as Validation
import Mimir.FaultWire as FaultWire

data External : Exchange.Effect → Set where
  deliver : ∀ response → External (Exchange.deliver response)

data Database : Set where
  disconnected connected : Database

-- Admission is checked for each tool request. A successful connection
-- attempt supplies admission when there is no usable existing connection.
data Admission : Database → Set where
  reuse : Admission connected
  restore : Admission disconnected

searchResultLimit : ℕ
searchResultLimit = 1048576

```

Mimir measures the compact JSON bytes supplied by the trusted serializer. Counting an independent size would let identical replies take opposite branches. For example an escaped newline takes two bytes in the JSON string. The serialized result is the quantity the receiver must handle. Counting rows alone
would admit one enormous passage and reject a useful set of short ones.
`oversizedSearchResult` supplies the correction path for the bounded searches.
Returning a truncated success instead would conceal that the requested result did
not fit.

```agda
boundedSearch : Text → Bool
boundedSearch name with name ≟Text toList "query_document"
... | yes _ = true
... | no _ with name ≟Text toList "query_learning_context"
...   | yes _ = true
...   | no _ = false

oversizedSearchResult : Text → ℕ → JSON.Value
oversizedSearchResult name bytes = Encoding.object
  (("status" , JSON.string (toList "needs_correction")) ∷
   ("code" , JSON.string (toList "result_too_large")) ∷
   ("tool" , JSON.string name) ∷
   ("actual_bytes" , JSON.unsigned bytes) ∷
   ("max_bytes" , JSON.unsigned searchResultLimit) ∷
   ("reason" , JSON.string (toList "The serialized search result exceeds the MCP tool result limit.")) ∷
   ("next_action" , JSON.string (toList "Retry with a smaller positive limit or a narrower search. If one result is still too large, refine the query or project scope.")) ∷ [])

searchReply : Text → ℕ → JSON.Value → JSON.Value
searchReply name bytes value with boundedSearch name
... | false = value
... | true with bytes ≤? searchResultLimit
...   | yes _ = value
...   | no _ = oversizedSearchResult name bytes

unboundedToolsKeepResult : ∀ name bytes value → boundedSearch name ≡ false →
  searchReply name bytes value ≡ value
unboundedToolsKeepResult name bytes value unbounded rewrite unbounded = refl

fittingSearchKeepsResult : ∀ name bytes value → bytes ≤ searchResultLimit →
  searchReply name bytes value ≡ value
fittingSearchKeepsResult name bytes value fits with boundedSearch name
... | false = refl
... | true with bytes ≤? searchResultLimit
...   | yes _ = refl
...   | no over = ⊥-elim (over fits)

oversizedSearchReturnsCorrection : ∀ name bytes value → boundedSearch name ≡ true →
  (bytes ≤ searchResultLimit → ⊥) →
  searchReply name bytes value ≡ oversizedSearchResult name bytes
oversizedSearchReturnsCorrection name bytes value bounded over rewrite bounded
  with bytes ≤? searchResultLimit
... | yes fits = ⊥-elim (over fits)
... | no _ = refl

module Compose (environment : Application.Environment) (format : Encoding.Formatting)
  (conversion : Conversion.Contract) where
  module H = Handler.Run environment format conversion
    using (Diagnostic; operationFailed; userDecisionRequired; invalidArguments; unknownTool; Result; Handled)
  module A = Application.Run environment using (Result; Event; failed; mutated; documentQueryResult)

```

## Choose the reply from the application result

A completed operation supplies its public value. Invalid arguments and unknown
tools supply correction guidance. An operation failure or a required decision
supplies a request for input. Both search tools check the UTF-8 byte length
of the serialized JSON value carried in the MCP text result. Above 1 MiB the
caller receives a correction with the measured size, maximum size, and
guidance for narrowing the request. Results within the limit retain the
original value, including when the caller omitted the optional result count.

The formatter can describe a diagnostic. The cases in Materialized determine
the kind of reply. In particular, a database failure while publishing a belief
gives guidance to resolve the prerequisite and retry after cleanup.

```agda
  -- The formatter cannot select application success.
  module WithDiagnostic (render : H.Diagnostic → Text)
    where
    diagnostic : H.Diagnostic → Text
    diagnostic (H.operationFailed (A.failed detail)) = detail
    diagnostic (H.operationFailed (A.documentQueryResult (DocumentQuery.unavailable detail))) = detail
    diagnostic (H.operationFailed (A.mutated (Mutation.embeddingFailed (BeliefEmbedding.publicationFailed detail)))) =
      detail ++ toList ". No belief was saved. Resolve the reported database problem and retry."
    diagnostic cause = render cause

    decisionRequest : Text → Text → JSON.Value
    decisionRequest reason guidance = Encoding.object
      (("status" , JSON.string (toList "needs_input")) ∷
       ("reason" , JSON.string reason) ∷
       ("next_action" , JSON.string guidance) ∷
       ("interaction" , JSON.string (toList "ask_user")) ∷ [])

    argumentCorrection : Validation.Fault → JSON.Value
    argumentCorrection fault = Encoding.object
      (("status" , JSON.string (toList "needs_correction")) ∷
       ("path" , JSON.array (map FaultWire.encodeSegment (Validation.Fault.path fault))) ∷
       ("fault" , FaultWire.encode fault) ∷
       ("reason" , JSON.string (Validation.Fault.explanation fault)) ∷
       ("next_action" , JSON.string (toList "Correct the request using the reason and path, then retry. Consult the tool schema or ask the user if the intended value is unclear.")) ∷ [])

    toolCorrection : Text → JSON.Value
    toolCorrection name = Encoding.object
      (("status" , JSON.string (toList "needs_correction")) ∷
       ("tool" , JSON.string name) ∷
       ("reason" , JSON.string (toList "This tool name is not available.")) ∷
       ("next_action" , JSON.string (toList "Call tools/list and retry with the intended name. Ask the user if the intent is unclear.")) ∷ [])

    data Materialized (name : Text) : H.Result → Text ⊎ JSON.Value → Set where
      recoveryNeeded : ∀ cause → Materialized name (inj₁ (H.operationFailed cause))
        (inj₂ (decisionRequest (diagnostic (H.operationFailed cause))
          (toList "Explain the reported problem and the affected request. Resolve its stated prerequisite or ask the user for the required decision, then retry the original request from the beginning after rollback and cleanup. Do not report the request as completed.")))
      decision : ∀ reason guidance → Materialized name (inj₁ (H.userDecisionRequired reason guidance))
        (inj₂ (decisionRequest reason guidance))
      invalid : ∀ fault → Materialized name (inj₁ (H.invalidArguments fault)) (inj₂ (argumentCorrection fault))
      unknown : ∀ requested → Materialized name (inj₁ (H.unknownTool requested)) (inj₂ (toolCorrection requested))
      value : ∀ schema → Materialized name (inj₂ schema)
        (inj₂ (searchReply name (Data.List.length (Conversion.Contract.compactJSON conversion schema)) schema))

```

## Establish what the caller receives

The proofs pin each diagnostic to its application reply. A required decision
carries the reason and guidance from the handler. An argument refusal carries
the field path at the top level and includes the full fault for clients that
read its code, message, or path. An unknown-tool reply names the requested
tool and directs the caller to `tools/list`. The general result covers every
handler diagnostic that can be materialized. Each travels as an MCP tool
result with an application status, so the caller can tell correction and
recovery from ordinary completion.

```agda
    decisionIsNotAnError : ∀ {name} reason guidance reply →
      Materialized name (inj₁ (H.userDecisionRequired reason guidance)) reply →
      reply ≡ inj₂ (decisionRequest reason guidance)
    decisionIsNotAnError reason guidance ._ (decision .reason .guidance) = refl

    invalidArgumentsAreCorrectable : ∀ {name} fault reply →
      Materialized name (inj₁ (H.invalidArguments fault)) reply → reply ≡ inj₂ (argumentCorrection fault)
    invalidArgumentsAreCorrectable fault ._ (invalid .fault) = refl

    diagnosticHasRecoveryReply : ∀ {name} cause → Σ JSON.Value (λ value →
      Materialized name (inj₁ cause) (inj₂ value))
    diagnosticHasRecoveryReply (H.operationFailed cause) = _ , recoveryNeeded cause
    diagnosticHasRecoveryReply (H.userDecisionRequired reason guidance) = _ , decision reason guidance
    diagnosticHasRecoveryReply (H.invalidArguments fault) = _ , invalid fault
    diagnosticHasRecoveryReply (H.unknownTool name) = _ , unknown name

    -- Public diagnostics are dialogue, never a fatal transport result. This
    -- covers every materialized failure, not only a chosen example or cause.
    diagnosticCannotBeFatal : ∀ {name} cause reply → Materialized name (inj₁ cause) reply →
      Σ JSON.Value (λ value → reply ≡ inj₂ value)
    diagnosticCannotBeFatal _ _ (recoveryNeeded cause) = _ , refl
    diagnosticCannotBeFatal _ _ (decision reason guidance) = _ , refl
    diagnosticCannotBeFatal _ _ (invalid fault) = _ , refl
    diagnosticCannotBeFatal _ _ (unknown name) = _ , refl

```

## Keep the application evidence when composing the exchange

The execution relation follows the exchange one event at a time. A transport
delivery keeps the store unchanged. A tool call uses the store before and after
the application handler, carries the typed operation trace, and continues the
exchange from the resulting store. The MCP transport can start while the
database is unavailable. An admitted tool call may open a database connection,
and a failed or timed-out attempt returns a refusal without running the tool.
Once an operation starts, losing its reply does not establish whether the
operation changed the store. The server reports the uncertainty and consumes
the request without replaying it. Initialization and tool discovery use the
transport alone. `transportPreserved` recovers the ordinary exchange trace by
forgetting the database and application evidence.

```agda
    noConnection : Text → Text ⊎ JSON.Value
    noConnection reason = inj₂ (decisionRequest reason
      (toList "Resubmit the request after the database is available. The tool did not run."))

    uncertainOutcome : Text → Text ⊎ JSON.Value
    uncertainOutcome reason = inj₂ (decisionRequest reason
      (toList "The tool may have changed stored data. Verify its outcome before resubmitting."))

    data Completed (name : Text) : H.Result → Database → Text ⊎ JSON.Value → Set where
      reported : ∀ {result database reply} → Materialized name result reply → Completed name result database reply
      replyLost : ∀ {result} reason → Completed name result disconnected (uncertainOutcome reason)

    data Event : Set where
      external : (effect : Exchange.Effect) → External effect → Exchange.Reply effect → Event
      tool : Envelope.Identity → Envelope.Text → JSON.Value → List A.Event → Text ⊎ JSON.Value → Event
      unavailable : Envelope.Identity → Envelope.Text → JSON.Value → Text → Event

    outer : Event → Exchange.Event
    outer (external effect permitted reply) = effect , reply
    outer (tool identityValue name args events reply) = Exchange.handleTool identityValue name args , reply
    outer (unavailable identityValue name args reason) = Exchange.handleTool identityValue name args , noConnection reason

    -- A missing argument or unknown name cannot become a connection
    -- failure. The availability check needs a fully decoded request.
    record Decoded (name : Text) (args : JSON.Value) : Set where
      field operation : Catalog.Tool
            requestValue : Public.Request
            known : Handler.lookup name ≡ just operation
            parsed : Public.Decode.readTool conversion operation args ≡ inj₂ requestValue

    data Runs : Database → Exchange.Script Exchange.Outcome → Store.World → List Event →
      Database → Store.World → Exchange.Outcome → Set where
      returned : ∀ {database result store} → Runs database (Exchange.done result) store [] database store result
      external : ∀ {database effect continuation before events final after result} permitted reply →
        Runs database (continuation reply) before events final after result →
        Runs database (Exchange.ask effect continuation) before (external effect permitted reply ∷ events) final after result
      tool : ∀ {database identityValue name args continuation before applicationEvents
                applicationResult completed middle reply events final after result} →
        Envelope.Supported identityValue → Admission database →
        H.Handled identityValue name args before applicationEvents applicationResult middle →
        Completed name applicationResult completed reply → Runs completed (continuation reply) middle events final after result →
        Runs database (Exchange.ask (Exchange.handleTool identityValue name args) continuation) before
          (tool identityValue name args applicationEvents reply ∷ events) final after result
      unavailable : ∀ {identityValue name args continuation before events final after result} reason →
        Envelope.Supported identityValue → Decoded name args → Runs disconnected (continuation (noConnection reason)) before events final after result →
        Runs disconnected (Exchange.ask (Exchange.handleTool identityValue name args) continuation) before
          (unavailable identityValue name args reason ∷ events) final after result

    handlerRequiresID : ∀ {database before events final after result id name args continuation} →
      Runs database (Exchange.ask (Exchange.handleTool id name args) continuation)
        before events final after result → Envelope.Supported id
    handlerRequiresID (external () _ _)
    handlerRequiresID (tool valid _ _ _ _) = valid
    handlerRequiresID (unavailable _ valid _ _) = valid

    transportPreserved : ∀ {database program before events final after result} →
      Runs database program before events final after result →
      Exchange.Runs program (map outer events) result
    transportPreserved returned = Exchange.returned _
    transportPreserved (external permitted reply proof) = Exchange.replied _ _ reply (transportPreserved proof)
    transportPreserved (tool _ admission handled completed proof) = Exchange.replied _ _ _ (transportPreserved proof)
    transportPreserved (unavailable reason _ _ proof) = Exchange.replied _ _ (noConnection reason) (transportPreserved proof)

    Invocation : Set
    Invocation = Envelope.Identity × Envelope.Text × JSON.Value

    dispatches : List Event → List Invocation
    dispatches [] = []
    dispatches (external _ _ _ ∷ events) = dispatches events
    dispatches (tool identityValue name args _ _ ∷ events) = (identityValue , name , args) ∷ dispatches events
    dispatches (unavailable _ _ _ _ ∷ events) = dispatches events

    responsePreserves : ∀ {database before events final after result} (identityValue : Envelope.Identity) response →
      Runs database (Exchange.respond identityValue response) before events final after result →
      dispatches events ≡ [] × final ≡ database × after ≡ before × result ≡ Exchange.nextLine
    responsePreserves (Envelope.identity false _) response returned = refl , refl , refl , refl
    responsePreserves (Envelope.identity true _) response (external (deliver .response) tt returned) =
      refl , refl , refl , refl

    afterToolPreserves : ∀ {database before events final after result} (identityValue : Envelope.Identity) reply →
      Runs database (Exchange.afterTool identityValue reply) before events final after result →
      dispatches events ≡ [] × final ≡ database × after ≡ before × result ≡ Exchange.nextLine
    afterToolPreserves identityValue (inj₁ message) proof = responsePreserves identityValue _ proof
    afterToolPreserves identityValue (inj₂ payload) proof = responsePreserves identityValue _ proof

    refusalPreserves : ∀ {database before events final after result} →
      Runs database Exchange.refusedID before events final after result →
      dispatches events ≡ [] × final ≡ database × after ≡ before × result ≡ Exchange.nextLine
    refusalPreserves (external (deliver _) tt returned) = refl , refl , refl , refl

    rejectedToolPreserves : ∀ {database before events final after result} id name args →
      Envelope.usable id ≡ false →
      Runs database (Exchange.admit id (Envelope.callTool name args)) before events final after result →
      dispatches events ≡ [] × final ≡ database × after ≡ before × result ≡ Exchange.nextLine
    rejectedToolPreserves id name args bad rewrite Exchange.rejectedTool id name args bad = refusalPreserves

    failedAdmissionPreserves : ∀ {before events final after result identityValue name args} (valid : Envelope.Supported identityValue) reason →
      Runs disconnected (Exchange.dispatch identityValue valid (Envelope.callTool name args)) before
        (unavailable identityValue name args reason ∷ events) final after result →
      dispatches events ≡ [] × final ≡ disconnected × after ≡ before × result ≡ Exchange.nextLine
    failedAdmissionPreserves {identityValue = identityValue} valid reason (unavailable .reason _ _ reply) =
      afterToolPreserves identityValue (noConnection reason) reply

```

A successful dispatch followed by failed delivery must not lead this exchange to
dispatch again. This bound concerns a single trace. A new request from a
reconnecting client is a separate trace and still needs application-level replay
rules. The initialization and tool-list lemmas below also identify work that can
finish without storage.

```agda
    toolDispatchesAtMostOnce : ∀ {database before events final after result identityValue name args} (valid : Envelope.Supported identityValue) →
      Runs database (Exchange.dispatch identityValue valid (Envelope.callTool name args)) before events final after result →
      (dispatches events ≡ []) ⊎ (dispatches events ≡ ((identityValue , name , args) ∷ []))
    toolDispatchesAtMostOnce {identityValue = identityValue} {name} {args} valid
      (tool {reply = reply} _ admission handled completed response) =
      inj₂ (cong ((identityValue , name , args) ∷_) (proj₁ (afterToolPreserves identityValue reply response)))
    toolDispatchesAtMostOnce {identityValue = identityValue} valid (unavailable reason _ _ response) =
      inj₁ (proj₁ (afterToolPreserves identityValue (noConnection reason) response))

    respondRun : ∀ (identityValue : Envelope.Identity) response database store →
      Σ (List Event) (λ events → Runs database (Exchange.respond identityValue response)
        store events database store Exchange.nextLine)
    respondRun (Envelope.identity false _) response database store = [] , returned
    respondRun (Envelope.identity true _) response database store =
      (external (Exchange.deliver response) (deliver response) tt ∷ []) ,
      external (deliver response) tt returned

    initializeWithoutDatabase : ∀ identityValue (valid : Envelope.Supported identityValue) store → Σ (List Event) (λ events →
      Runs disconnected (Exchange.dispatch identityValue valid Envelope.initialize)
        store events disconnected store Exchange.nextLine)
    initializeWithoutDatabase identityValue valid store = respondRun identityValue _ disconnected store

    listToolsWithoutDatabase : ∀ identityValue (valid : Envelope.Supported identityValue) store → Σ (List Event) (λ events →
      Runs disconnected (Exchange.dispatch identityValue valid Envelope.listTools)
        store events disconnected store Exchange.nextLine)
    listToolsWithoutDatabase identityValue valid store = respondRun identityValue _ disconnected store

    afterToolRun : ∀ identityValue reply database store →
      Σ (List Event) (λ events → Runs database (Exchange.afterTool identityValue reply)
        store events database store Exchange.nextLine)
    afterToolRun identityValue (inj₁ message) database store = respondRun identityValue _ database store
    afterToolRun identityValue (inj₂ payload) database store = respondRun identityValue _ database store

    -- Given restored admission and a handler execution, a fresh exchange can
    -- finish on the same transport. Its outcome may be another refusal.
    restoredRequestRuns : ∀ {before middle identityValue name args applicationEvents applicationResult completed reply} →
      (valid : Envelope.Supported identityValue) → H.Handled identityValue name args before applicationEvents applicationResult middle →
      Completed name applicationResult completed reply →
      Σ (List Event) (λ events →
        Runs disconnected (Exchange.dispatch identityValue valid (Envelope.callTool name args)) before
          (tool identityValue name args applicationEvents reply ∷ events) completed middle Exchange.nextLine)
    restoredRequestRuns {identityValue = identityValue} {completed = database} {reply = reply} valid handled completed
      with afterToolRun identityValue reply database _
    ... | events , response = events , tool valid restore handled completed response
```

## Where Rust implements the boundary

The [stdio dispatcher](../../crates/mcp/src/protocol.rs#L246) applies
[revision selection](McpEnvelope.lagda.md) before it can reach
[the tool handler](../../crates/mcp/src/main.rs#L60). The handler checks
arguments before opening a database connection. For example, an invalid
limit never reaches storage. The [reply formatter](../../crates/mcp/src/protocol.rs#L285)
keeps the request ID and selects the correction format for that revision.
