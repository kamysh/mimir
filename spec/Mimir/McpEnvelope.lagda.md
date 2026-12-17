# Which incoming messages require a reply?

Separate requests carrying an identifier from notifications. Manufacturing an
identifier would create a response that no caller requested.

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

## Check the envelope before granting dispatch

Require a JSON object with the exact version string 2.0 and a string method.
A tools/list request missing the version receives an invalid-request error
even when the ID is valid. Ignoring the version makes incompatible clients
look healthy. Reject duplicate object members recursively in the JSON reader
before extraction. Last-occurrence normalization below concerns constructed
values only. It gives no permission to accept repeated keys on the wire.

```agda
{-# OPTIONS --safe #-}
-- Extraction retains the distinction between no field and a present null.
-- Only admission can authorize a request.
module Mimir.McpEnvelope where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_; map)
import Data.List.Properties as List
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_,_)
open import Data.String using (String; toList)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Mimir.StructuredValue as JSON
open import Mimir.Text public using (Text)
open import Mimir.SourceReview using (_≟Text_)

literal : String → Text
literal = toList

get : Text → JSON.Value → Maybe JSON.Value
get name (JSON.object fields) = JSON.Object.normalize fields name
get name _ = nothing

orDefault : JSON.Value → Maybe JSON.Value → JSON.Value
orDefault fallback nothing = fallback
orDefault fallback (just value) = value

asText : Maybe JSON.Value → Text
asText (just (JSON.string values)) = values
asText _ = []

record Identity : Set where
  constructor identity
  field reply : Bool; value : JSON.Value

identify : Maybe JSON.Value → Identity
identify nothing = identity false JSON.null
identify (just value) = identity true value

```

## Which identity permits a request?

The caller chooses a string or an integer. Keep the supplied value and type
through dispatch, cancellation and reply. For example, the string "7" and
the number 7 can identify different requests. A negative integer and zero
are also valid. The input decoder supplies signed and unsigned integers.
Floating values, including a floating representation of a whole number,
booleans, arrays, objects and explicit null are invalid. Absence of the
field cannot authorize a tool call. An empty string is still a string.

Requiring only strings would simplify matching but exclude clients that
count their requests. Converting every integer to text would merge the
two requests above. Preserving the original type takes an extra distinction
and lets the caller match its own reply. An ID belongs to the exchange.
A second call with the same ID cannot establish that an earlier write
succeeded. Use the business operation's own readback rule for that.

```agda
usable : Identity → Bool
usable (identity true (JSON.string _)) = true
usable (identity true (JSON.signed _)) = true
usable (identity true (JSON.unsigned _)) = true
usable _ = false

data Supported : Identity → Set where
  textual : ∀ text → Supported (identity true (JSON.string text))
  signedInteger : ∀ number → Supported (identity true (JSON.signed number))
  unsignedInteger : ∀ number → Supported (identity true (JSON.unsigned number))

acceptsSupported : ∀ {id} → Supported id → usable id ≡ true
acceptsSupported (textual _) = refl
acceptsSupported (signedInteger _) = refl
acceptsSupported (unsignedInteger _) = refl

onlySupported : ∀ id → usable id ≡ true → Supported id
onlySupported (identity false _) ()
onlySupported (identity true (JSON.string text)) _ = textual text
onlySupported (identity true (JSON.signed n)) _ = signedInteger n
onlySupported (identity true (JSON.unsigned n)) _ = unsignedInteger n
onlySupported (identity true JSON.null) ()
onlySupported (identity true (JSON.boolean _)) ()
onlySupported (identity true (JSON.floating _)) ()
onlySupported (identity true (JSON.array _)) ()
onlySupported (identity true (JSON.object _)) ()

record Request : Set where
  constructor request
  field identityValue : Identity; method : Text; params : JSON.Value; validEnvelope : Bool

validFields : JSON.Object.View → Bool
validFields fields with fields (literal "jsonrpc") | fields (literal "method")
... | just (JSON.string version) | just (JSON.string method) with version ≟Text literal "2.0"
...   | yes _ = true
...   | no _ = false
validFields fields | _ | _ = false

extractFields : JSON.Object.View → Request
extractFields fields = request (identify (fields (literal "id")))
  (asText (fields (literal "method"))) (orDefault (JSON.object []) (fields (literal "params"))) (validFields fields)

extract : JSON.Value → Request
extract (JSON.object fields) = extractFields (JSON.Object.normalize fields)
extract _ = extractFields (λ _ → nothing)

data Command : Set where
  initialize listTools : Command
  callTool : Text → JSON.Value → Command
  unknownMethod : Text → Command

route : Text → JSON.Value → Command
route method params with method ≟Text literal "initialize"
... | yes matched = initialize
... | no other with method ≟Text literal "tools/list"
...   | yes matched = listTools
...   | no otherList with method ≟Text literal "tools/call"
...     | yes matched = callTool (asText (get (literal "name") params))
        (orDefault (JSON.object []) (get (literal "arguments") params))
...     | no otherCall = unknownMethod method

dispatch : Request → Command
dispatch value = route (Request.method value) (Request.params value)

-- Decoding a method determines its meaning but grants no execution authority.
methodIndependentOfIdentity : ∀ first second method params valid →
  dispatch (request first method params valid) ≡ dispatch (request second method params valid)
methodIndependentOfIdentity first second method params valid = refl

presentIDRetained : ∀ id → Identity.value (identify (just id)) ≡ id
presentIDRetained id = refl

missingParamsDefault : ∀ fallback → orDefault fallback nothing ≡ fallback
missingParamsDefault fallback = refl

presentParamsPreserved : ∀ value → orDefault (JSON.object []) (just value) ≡ value
presentParamsPreserved value = refl

lastIDRetained : ∀ id fields →
  Identity.value (Request.identityValue (extract (JSON.object
    (fields ++ ((literal "id" , id) ∷ []))))) ≡ id
lastIDRetained id fields rewrite JSON.Object.lastOccurrenceWins fields (literal "id") id = refl
```
