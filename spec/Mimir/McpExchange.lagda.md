# How does a request become a delivered result?

Distinguish completing the operation from delivering its reply. A lost reply to a
publication needs reconciliation even if the connection closes normally
afterward.

A call is accepted and the operation fails. Return the error under
the original ID.

Dropping failures is simpler but leaves a caller waiting after
the command has ended.

A notification and a tool call with a missing identifier both reach the server
without a usable return address. Treating them identically would permit an
unacknowledged mutation. `handleTool` and `deliver` expose the two effects to check
separately. The refusal must prevent tool execution even if there is a protocol
error to return.

```agda
{-# OPTIONS --safe #-}
-- One server exchange. Response delivery is an external boundary: a
-- completed transaction's result reaches the client.
module Mimir.McpExchange where

open import Data.Bool using (true; false; T)
open import Data.List using (List; []; _++_; take; length)
open import Data.Integer using (ℤ; -[1+_])
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Data.Empty using (⊥-elim)
open import Mimir.SourceReview using (_≟Text_)
open import Relation.Nullary using (yes; no)
open import Mimir.Text using (Text)
open import Data.String using (toList)
import Mimir.StructuredValue as JSON
import Mimir.McpEnvelope as Envelope
import Mimir.Effects as Effects

data Payload : Set where
  initialized tools : Payload
  content : JSON.Value → Payload

data Response : Set where
  ok : JSON.Value → Payload → Response
  error : JSON.Value → ℤ → Text → Response

data Effect : Set where
  handleTool : Envelope.Identity → Envelope.Text → JSON.Value → Effect
  deliver : Response → Effect

Reply : Effect → Set
Reply (handleTool identityValue name args) = Text ⊎ JSON.Value
Reply (deliver response) = ⊤

module E = Effects.Protocol Effect Reply
open E public

data Outcome : Set where nextLine : Outcome

emit : Response → Script Outcome
emit response = ask (deliver response) (λ _ → done nextLine)

respond : Envelope.Identity → Response → Script Outcome
respond identityValue response with Envelope.Identity.reply identityValue
... | false = done nextLine
... | true = emit response

afterTool : Envelope.Identity → Text ⊎ JSON.Value → Script Outcome
afterTool identityValue (inj₁ message) = respond identityValue (error (Envelope.Identity.value identityValue) -[1+ 31999 ] message)
afterTool identityValue (inj₂ value) = respond identityValue (ok (Envelope.Identity.value identityValue) (content value))

```

## When can a tool run?

A client can use the same correction across versions if the code, ID and
instruction agree. Use the literal diagnostic in each branch below. For
example an invalid ID requires a string or integer, whereas an invalid
envelope requires a version and method. A generic parse error would give
the caller the wrong action.

An ID lets the client associate a result with the operation it requested.
For example, a deletion sent without an ID must return invalid request
(−32600) with a null response ID before any handler runs. Inventing an ID
would let the operation finish but the caller would have no agreed way to
recognize its result. A notification such as notifications/initialized
omits the ID and needs no reply. The method prefix distinguishes that case.
An explicit null is a supplied, invalid ID.

Require evidence of a supported ID even when resuming after a connection
failure. This adds a premise to every dispatch but prevents a second entry
point from silently bypassing the check.

```agda
dispatch : (id : Envelope.Identity) → Envelope.Supported id → Envelope.Command → Script Outcome
dispatch identityValue _ Envelope.initialize = respond identityValue (ok (Envelope.Identity.value identityValue) initialized)
dispatch identityValue _ Envelope.listTools = respond identityValue (ok (Envelope.Identity.value identityValue) tools)
dispatch identityValue _ (Envelope.callTool name args) = ask (handleTool identityValue name args) (afterTool identityValue)
dispatch identityValue _ (Envelope.unknownMethod name) = respond identityValue
  (error (Envelope.Identity.value identityValue) -[1+ 32600 ]
    (toList "Method not found. Use a supported MCP method; ask the user if the intended method is unclear."))

toolRequestCarriesIdentity : ∀ identityValue (valid : Envelope.Supported identityValue) name args →
  dispatch identityValue valid (Envelope.callTool name args) ≡
    ask (handleTool identityValue name args) (afterTool identityValue)
toolRequestCarriesIdentity identityValue valid name args = refl

refusedID : Script Outcome
refusedID = emit (error JSON.null -[1+ 32599 ]
  (toList "Supply a string or integer request ID. No tool was executed."))

prefix : Text
prefix = toList "notifications/"

invalid : Envelope.Identity → Envelope.Command → Script Outcome
invalid _ (Envelope.callTool _ _) = refusedID
invalid _ Envelope.initialize = refusedID
invalid _ Envelope.listTools = refusedID
invalid (Envelope.identity true _) (Envelope.unknownMethod _) = refusedID
invalid (Envelope.identity false _) (Envelope.unknownMethod method)
  with take (length prefix) method ≟Text prefix
... | yes _ = done nextLine
... | no _ = refusedID

data Check (id : Envelope.Identity) : Set where
  allowed : Envelope.Supported id → Check id
  refused : Envelope.usable id ≡ false → Check id

check : ∀ id → Check id
check id with Envelope.usable id in eq
... | true = allowed (Envelope.onlySupported id eq)
... | false = refused eq

admit : Envelope.Identity → Envelope.Command → Script Outcome
admit id cmd with check id
... | allowed valid = dispatch id valid cmd
... | refused _ = invalid id cmd

exchange : Envelope.Request → Script Outcome
exchange req with Envelope.Request.validEnvelope req
... | false = emit (error (Envelope.Identity.value (Envelope.Request.identityValue req)) -[1+ 32599 ]
  (toList "Supply jsonrpc 2.0 and a string method. No tool was executed."))
... | true = admit (Envelope.Request.identityValue req) (Envelope.dispatch req)

acceptedTool : ∀ id name args → Envelope.Supported id →
  admit id (Envelope.callTool name args) ≡ ask (handleTool id name args) (afterTool id)
acceptedTool id name args valid with check id
... | allowed _ = refl
... | refused bad = ⊥-elim (subst T (trans (sym (Envelope.acceptsSupported valid)) bad) tt)

rejectedTool : ∀ id name args → Envelope.usable id ≡ false →
  admit id (Envelope.callTool name args) ≡ refusedID
rejectedTool id name args bad with check id
... | refused _ = refl
... | allowed valid = ⊥-elim (subst T (trans (sym (Envelope.acceptsSupported valid)) bad) tt)

```

Compare this law with `notificationHasNoEffect`. One caller attempted a request and
needs a correction. The other deliberately sent a notification. For supported calls
`successKeepsID` and `failureKeepsID` require the client to be able to correlate
either outcome.

```agda
missingToolIDRefused : ∀ placeholder params →
  exchange (Envelope.request (Envelope.identity false placeholder) (toList "tools/call") params true) ≡ refusedID
missingToolIDRefused placeholder params = refl

notificationHasNoEffect : ∀ placeholder suffix params →
  exchange (Envelope.request (Envelope.identity false placeholder) (prefix ++ suffix) params true) ≡ done nextLine
notificationHasNoEffect placeholder suffix params = refl

invalidCallRefused : ∀ id params → Envelope.usable id ≡ false →
  exchange (Envelope.request id (toList "tools/call") params true) ≡ refusedID
invalidCallRefused id params = rejectedTool id
  (Envelope.asText (Envelope.get (toList "name") params))
  (Envelope.orDefault (JSON.object []) (Envelope.get (toList "arguments") params))

supportedEmits : ∀ {id} → Envelope.Supported id → (response : Response) →
  respond id response ≡ emit response
supportedEmits (Envelope.textual _) response = refl
supportedEmits (Envelope.signedInteger _) response = refl
supportedEmits (Envelope.unsignedInteger _) response = refl

successKeepsID : ∀ {id} → Envelope.Supported id → ∀ value →
  afterTool id (inj₂ value) ≡ emit (ok (Envelope.Identity.value id) (content value))
successKeepsID valid value = supportedEmits valid _

failureKeepsID : ∀ {id} → Envelope.Supported id → ∀ message →
  afterTool id (inj₁ message) ≡ emit (error (Envelope.Identity.value id) -[1+ 31999 ] message)
failureKeepsID valid message = supportedEmits valid _

parseError : Text → Script Outcome
parseError message = emit (error JSON.null -[1+ 32699 ]
  (toList "Invalid JSON: " ++ message ++ toList ". Correct the request and retry."))
```
