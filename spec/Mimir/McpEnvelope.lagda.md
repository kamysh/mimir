# Which incoming messages require a reply?

Separate requests carrying an identifier from notifications. Manufacturing an
identifier would create a response that no caller requested.

A tool call without an ID cannot be correlated. A notification does
not need a reply.

Inventing IDs lets the server respond but leaves the caller
unable to match the result.

## Check the envelope before granting dispatch

Require a JSON object with the exact version string 2.0 and a string method.
A tools/list request missing the version receives an invalid-request error
even when the ID is valid. Ignoring the version makes incompatible clients
look healthy. Reject duplicate object members recursively in the JSON reader
before extraction. Last-occurrence normalization below concerns constructed
values only. It gives no permission to accept repeated keys on the wire.

There are two questions to ask about an identifier. Was the field supplied at all?
If supplied, can its value identify a request? `Identity` retains the first fact so
that an explicit invalid value does not silently acquire the semantics of a
notification.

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

```

Completeness alone would still allow an implementation that admitted floats as well
as integers. This converse recovers a supported constructor from every positive
test. It begins after JSON decoding. The classification of a numeric token by a real
parser requires its own evidence.

```agda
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

## Which protocol does a line use?

A Codex client can ask for server/discover before sending any tool call.
An older client sends initialize once. Guessing the client from its name
breaks proxies and clients that omit their identity. Instead we distinguish
the four handshake revisions by their dates and the July 2026 revision
by the metadata on each request. This follows the MCP versioning rules
at https://modelcontextprotocol.io/specification/2026-07-28/basic/versioning.

The definitions above handle a single unnegotiated Mimir request. The
outer stdio layer below runs after envelope and ID checks and before
that application exchange. It handles control messages itself. Only an
admitted tools/call can reach the existing argument decoder. In particular
a ping, discovery or invalid negotiation never needs PostgreSQL.

A fresh process accepts older Mimir scripts that call tools directly.
After initialize the client must send notifications/initialized before
using those tools. Ping works during startup. Refuse repeated handshakes
instead of switching the rules under queued calls. For an unknown offer,
return the newest handshake revision so the client can decide whether
to proceed. A client requesting 2025-03-26 must get that exact version,
because only that revision admits a nonempty JSON-RPC batch.

```agda
module Protocol where
  open import Data.Bool using (_∧_; _∨_)
  open import Data.Nat using (ℕ)
  open import Data.Product using (_×_)

  data Legacy : Set where
    nov24 mar25 jun25 nov25 : Legacy

  date : Legacy → Text
  date nov24 = literal "2024-11-05"
  date mar25 = literal "2025-03-26"
  date jun25 = literal "2025-06-18"
  date nov25 = literal "2025-11-25"

  modern : Text
  modern = literal "2026-07-28"

  versions : List Text
  versions = modern ∷ map date (nov25 ∷ jun25 ∷ mar25 ∷ nov24 ∷ [])

  same : Text → Text → Bool
  same x y with x ≟Text y
  ... | yes _ = true
  ... | no _ = false

  choose : Text → Legacy
  choose t with same t (date nov24) | same t (date mar25) | same t (date jun25)
  ... | true | _ | _ = nov24
  ... | false | true | _ = mar25
  ... | false | false | true = jun25
  ... | false | false | false = nov25

  offered : ∀ v → choose (date v) ≡ v
  offered nov24 = refl
  offered mar25 = refl
  offered jun25 = refl
  offered nov25 = refl

  data State : Set where
    fresh perRequest : State
    waiting ready : Legacy → State

  acknowledge : State → State
  acknowledge (waiting v) = ready v
  acknowledge s = s

  data Wire : Set where
    script current : Wire
    negotiated : Legacy → Wire

  data Decision : Set where
    welcome : Legacy → Decision
    discover pong catalogue invoke : Wire → Decision
    invalidParams invalidRequest unavailable : Decision
    unsupported : Text → Decision

  after : State → Decision → State
  after _ (welcome v) = waiting v
  after fresh (discover current) = perRequest
  after fresh (catalogue current) = perRequest
  after fresh (invoke current) = perRequest
  after s _ = s

  handshake : State → Legacy → Decision
  handshake fresh v = welcome v
  handshake perRequest v = welcome v
  handshake _ _ = invalidRequest

  opens : ∀ t → acknowledge (after fresh (handshake fresh (choose t))) ≡ ready (choose t)
  opens t = refl

  admitsBatch : State → Bool
  admitsBatch (ready mar25) = true
  admitsBatch _ = false

  onlyMarch : ∀ s → admitsBatch s ≡ true → s ≡ ready mar25
  onlyMarch fresh ()
  onlyMarch perRequest ()
  onlyMarch (waiting _) ()
  onlyMarch (ready nov24) ()
  onlyMarch (ready mar25) _ = refl
  onlyMarch (ready jun25) ()
  onlyMarch (ready nov25) ()
```

## What can discovery change?

A modern request supplies io.modelcontextprotocol/protocolVersion and
io.modelcontextprotocol/clientCapabilities in params._meta. ClientInfo
is optional here. When present its name and version must be strings.
A version mismatch returns error −32022 with the requested and supported
versions, even when capabilities are missing. The client can then retry
the same operation with corrected metadata. Missing or malformed parameters
return −32602. Unknown methods return −32601 without an operational alarm.
A modern request never changes a negotiated legacy revision. In a fresh
process its first accepted operation turns off the script shortcut so
later requests cannot silently drop the version. The client can still
explicitly initialize a legacy session.

Both discovery and the single complete tools page advertise only what
Mimir offers. There are no cursors to resume. Discovery reports the
versions in newest first order and only the tools capability. Use private
caching with zero milliseconds so the next process cannot inherit an old
catalogue. All modern successes carry resultType complete. Initialization
reports the selected date, tools capability and the running Mimir version.
The legacy ping result is an empty object. Notifications never need an
answer. The existing cancellation rule still applies to active tool calls.

```agda
  obj str : Maybe JSON.Value → Bool
  obj (just (JSON.object _)) = true
  obj _ = false
  str (just (JSON.string _)) = true
  str _ = false

  optional : (Maybe JSON.Value → Bool) → Maybe JSON.Value → Bool
  optional test nothing = true
  optional test x = test x

  info : Maybe JSON.Value → Bool
  info nothing = false
  info (just v) = str (get (literal "name") v) ∧ str (get (literal "version") v)

  init : State → JSON.Value → Decision
  init s p with get (literal "protocolVersion") p
    | obj (get (literal "capabilities") p) ∧ info (get (literal "clientInfo") p)
  ... | just (JSON.string t) | true = handshake s (choose t)
  ... | _ | _ = invalidParams

  tools : Wire → Text → JSON.Value → Decision
  tools w m p with same m (literal "tools/list") | same m (literal "tools/call")
  ... | true | _ with get (literal "cursor") p
  ...   | nothing = catalogue w
  ...   | just _ = invalidParams
  tools script m p | false | true = invoke script
  tools w m p | false | true with str (get (literal "name") p)
    ∧ optional obj (get (literal "arguments") p)
  ... | true = invoke w
  ... | false = invalidParams
  tools w m p | false | false = unavailable

  old : State → Text → JSON.Value → Decision
  old s m p with same m (literal "initialize") | same m (literal "ping")
    | same m (literal "server/discover")
  ... | true | _ | _ = init s p
  ... | false | _ | true = invalidParams
  ... | false | true | false = pong script
  old fresh m p | false | false | false = tools script m p
  old perRequest m p | false | false | false = invalidParams
  old (waiting _) m p | false | false | false = invalidRequest
  old (ready v) m p | false | false | false = tools (negotiated v) m p

  versionKey capsKey infoKey : Text
  versionKey = literal "io.modelcontextprotocol/protocolVersion"
  capsKey = literal "io.modelcontextprotocol/clientCapabilities"
  infoKey = literal "io.modelcontextprotocol/clientInfo"

  tagged : Text → JSON.Value → JSON.Value → Text → Decision
  tagged m p meta t with same t modern
  ... | false = unsupported t
  ... | true with obj (get capsKey meta) ∧ optional info (get infoKey meta)
  ...   | false = invalidParams
  ...   | true with same m (literal "server/discover")
  ...     | true = discover current
  ...     | false = tools current m p

  select : State → Text → JSON.Value → JSON.Value → Decision
  select s m p meta with get versionKey meta
  ... | just (JSON.string t) = tagged m p meta t
  ... | just _ = invalidParams
  ... | nothing with get capsKey meta | get infoKey meta
  ...   | nothing | nothing = old s m p
  ...   | _ | _ = invalidParams

  decide : State → Text → JSON.Value → Decision
  decide s m p with obj (just p) ∧ optional obj (get (literal "_meta") p)
  ... | false = invalidParams
  ... | true = select s m p (orDefault (JSON.object []) (get (literal "_meta") p))

  retryVersion : ∀ s t m p meta → same t modern ≡ false →
    tagged m p meta t ≡ unsupported t × after s (tagged m p meta t) ≡ s
  retryVersion s t m p meta different rewrite different = refl , refl

  independent : ∀ t m p meta → get versionKey meta ≡ just (JSON.string t) →
    ∀ s → select s m p meta ≡ tagged m p meta t
  independent t m p meta found s rewrite found = refl
```

## What happens to errors and batches?

A malformed tool envelope or unknown tool in a protocol session is a
parameter error. For example an array in place of the arguments object
cannot reach a tool. Older clients also expect invalid tool arguments
as protocol errors. From November 2025 on, put a tool's own validation
failure in its result with isError true. Keep the correction details in
error.data or the text block respectively. A service failure after
admission is always a tool failure. Unnegotiated scripts keep their
original text replies. Do not retry a write on any of these paths.

For March 2025, process members sequentially in input order. Parallel
execution would let a read overtake an earlier write. Keep each original
identifier and each argument object's field order. A nested array is an
invalid member. Empty batches and arrays in other revisions get a single
invalid request error. Skip replies for notifications and cancelled work.
If every reply was skipped, write nothing. A transport loss stops the
remaining work. No batch is a transaction.

```agda
  data ToolOutcome : Set where
    unknownTool rejectedInput needsHelp succeeded : ToolOutcome
  data Shape : Set where
    textBlock toolError parameterError : Shape

  shape : Wire → ToolOutcome → Shape
  shape script _ = textBlock
  shape _ unknownTool = parameterError
  shape current rejectedInput = toolError
  shape (negotiated nov25) rejectedInput = toolError
  shape (negotiated _) rejectedInput = parameterError
  shape _ needsHelp = toolError
  shape _ succeeded = textBlock

  success : ∀ w → shape w succeeded ≡ textBlock
  success script = refl
  success current = refl
  success (negotiated _) = refl

  data Frame : Set where
    silence badArray : Frame
    replies : List JSON.Value → Frame

  collect : List (Maybe JSON.Value) → List JSON.Value
  collect [] = []
  collect (nothing ∷ rest) = collect rest
  collect (just reply ∷ rest) = reply ∷ collect rest

  frame : State → List (Maybe JSON.Value) → Frame
  frame _ [] = badArray
  frame s (x ∷ xs) with admitsBatch s
  ... | false = badArray
  ... | true with collect (x ∷ xs)
  ...   | [] = silence
  ...   | y ∷ ys = replies (y ∷ ys)

  ordered : ∀ xs ys → collect (xs ++ ys) ≡ collect xs ++ collect ys
  ordered [] ys = refl
  ordered (nothing ∷ xs) ys = ordered xs ys
  ordered (just x ∷ xs) ys rewrite ordered xs ys = refl

  noBatch : ∀ s xs → admitsBatch s ≡ false → frame s xs ≡ badArray
  noBatch s [] _ = refl
  noBatch s (_ ∷ _) closed rewrite closed = refl

  -- The application supplies the build version and the existing tool
  -- catalogue. Neither is chosen by a client or by an effect handler.
  pair : String → JSON.Value → Text × JSON.Value
  pair k v = literal k , v

  complete cache capability : List (Text × JSON.Value)
  complete = pair "resultType" (JSON.string (literal "complete")) ∷ []
  cache = pair "cacheScope" (JSON.string (literal "private")) ∷
          pair "ttlMs" (JSON.unsigned 0) ∷ complete
  capability = pair "capabilities"
    (JSON.object (pair "tools" (JSON.object []) ∷ [])) ∷ []

  discovery : JSON.Value
  discovery = JSON.object (pair "supportedVersions"
    (JSON.array (map JSON.string versions)) ∷ capability ++ cache)

  greeting : Text → Legacy → JSON.Value
  greeting build v = JSON.object
    (pair "protocolVersion" (JSON.string (date v)) ∷
     pair "serverInfo" (JSON.object
       (pair "name" (JSON.string (literal "mimir")) ∷
        pair "version" (JSON.string build) ∷ [])) ∷ capability)

  extras : Wire → List (Text × JSON.Value)
  extras current = cache
  extras _ = []

  page : Wire → List JSON.Value → JSON.Value
  page w entries = JSON.object (pair "tools" (JSON.array entries) ∷ extras w)

  mismatch : Text → JSON.Value
  mismatch requested = JSON.object
    (pair "requested" (JSON.string requested) ∷
     pair "supported" (JSON.array (map JSON.string versions)) ∷ [])

  data Effect : Set where
    local : JSON.Value → Effect
    fault : ℕ → Maybe JSON.Value → Effect
    application : Wire → Effect

  -- fault stores the magnitude of the negative JSON-RPC code.
  effect : Text → List JSON.Value → Decision → Effect
  effect build _ (welcome v) = local (greeting build v)
  effect _ _ (discover _) = local discovery
  effect _ _ (pong _) = local (JSON.object [])
  effect _ ts (catalogue w) = local (page w ts)
  effect _ _ (invoke w) = application w
  effect _ _ invalidParams = fault 32602 nothing
  effect _ _ invalidRequest = fault 32600 nothing
  effect _ _ unavailable = fault 32601 nothing
  effect _ _ (unsupported t) = fault 32022 (just (mismatch t))

  onlyInvocation : ∀ build ts d w → effect build ts d ≡ application w → d ≡ invoke w
  onlyInvocation _ _ (welcome _) _ ()
  onlyInvocation _ _ (discover _) _ ()
  onlyInvocation _ _ (pong _) _ ()
  onlyInvocation _ _ (catalogue _) _ ()
  onlyInvocation _ _ (invoke _) _ refl = refl
  onlyInvocation _ _ invalidParams _ ()
  onlyInvocation _ _ invalidRequest _ ()
  onlyInvocation _ _ unavailable _ ()
  onlyInvocation _ _ (unsupported _) _ ()
```
