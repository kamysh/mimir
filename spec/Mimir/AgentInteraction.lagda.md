# The agent interaction contract

An agent may investigate an open-ended problem, ask for information, explain
its reasoning, describe an obstacle, or claim that its work is complete. Each
of these acts needs a distinct message and an application-owned continuation.
An empty list of tool calls supplies none of those meanings.

This module defines the conversation envelope. Tool arguments remain JSON
text for the ordinary application decoder. Questions, context, explanations
and proposed remedies are unrestricted text. The contract makes no prediction
about which conclusion an investigation will reach.

```agda
{-# OPTIONS --safe #-}
module Mimir.AgentInteraction where

open import Data.Bool using (false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; Σ)
open import Data.String using (String; toList)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)
open import Mimir.RecordDecoding using (_>>=_)
import Mimir.StructuredValue as V
import Mimir.RecordDecoding as Record
import Mimir.JsonObjects as Objects
import Mimir.Validation as Validation

data Kind : Set where
  invoke question explanation obstruction completion : Kind

-- Every declared capability must appear in the response schema. Extending
-- Kind without extending the schema inventory leaves everyKind incomplete.
data Member (wanted : Kind) : List Kind → Set where
  here : ∀ rest → Member wanted (wanted ∷ rest)
  there : ∀ other {rest} → Member wanted rest → Member wanted (other ∷ rest)

kinds : List Kind
kinds = invoke ∷ question ∷ explanation ∷ obstruction ∷ completion ∷ []

everyKind : ∀ kind → Member kind kinds
everyKind invoke = here _
everyKind question = there _ (here _)
everyKind explanation = there _ (there _ (here _))
everyKind obstruction = there _ (there _ (there _ (here _)))
everyKind completion = there _ (there _ (there _ (there _ (here _))))

data Audience : Set where host user : Audience

audienceName : Audience → Text
audienceName host = toList "host"
audienceName user = toList "user"

readAudience : V.Value → Validation.Fault ⊎ Audience
readAudience raw = V.asString raw >>= λ name → choose name
  where
  choose : Text → Validation.Fault ⊎ Audience
  choose name with name ≟Text toList "host"
  ... | yes _ = inj₂ host
  ... | no _ with name ≟Text toList "user"
  ...   | yes _ = inj₂ user
  ...   | no _ = inj₁ (Validation.fault [] Validation.malformedInput
    "Choose host for information the application can obtain, or user for a decision that belongs to the user.")

data Message : Set where
  call : (name argumentsJSON : Text) → Message
  ask : Audience → (questionText context : Text) → Message
  explain : (reasoning : Text) → Message
  blocked : Audience → (reason requestedRemedy : Text) → Message
  claim : (explanation : Text) → Message

kindOf : Message → Kind
kindOf (call _ _) = invoke
kindOf (ask _ _ _) = question
kindOf (explain _) = explanation
kindOf (blocked _ _ _) = obstruction
kindOf (claim _) = completion

wireName : Kind → Text
wireName invoke = toList "call"
wireName question = toList "question"
wireName explanation = toList "explanation"
wireName obstruction = toList "obstacle"
wireName completion = toList "completion_claim"

data FieldType : Set where text audience : FieldType
record Field : Set where
  constructor slot
  field name : String; type : FieldType

layout : Kind → List Field
layout invoke = slot "name" text ∷ slot "arguments_json" text ∷ []
layout question = slot "recipient" audience ∷ slot "question" text ∷ slot "context" text ∷ []
layout explanation = slot "reasoning" text ∷ []
layout obstruction = slot "recipient" audience ∷ slot "reason" text ∷ slot "requested_remedy" text ∷ []
layout completion = slot "explanation" text ∷ []

pair : String → Text → Text × V.Value
pair key value = toList key , V.string value

body : Message → List (Text × V.Value)
body (call name arguments) = pair "name" name ∷ pair "arguments_json" arguments ∷ []
body (ask recipient questionText context) = pair "recipient" (audienceName recipient) ∷
  pair "question" questionText ∷ pair "context" context ∷ []
body (explain reasoning) = pair "reasoning" reasoning ∷ []
body (blocked recipient reason remedy) = pair "recipient" (audienceName recipient) ∷
  pair "reason" reason ∷ pair "requested_remedy" remedy ∷ []
body (claim conclusion) = pair "explanation" conclusion ∷ []

encode : Message → V.Value
encode message = V.object (pair "kind" (wireName (kindOf message)) ∷ body message)

requiredText : String → V.Object.View → Validation.Fault ⊎ Text
requiredText key = V.required (toList key) V.asString

readKind : Text → Validation.Fault ⊎ Kind
readKind name with name ≟Text wireName invoke
... | yes _ = inj₂ invoke
... | no _ with name ≟Text wireName question
...   | yes _ = inj₂ question
...   | no _ with name ≟Text wireName explanation
...     | yes _ = inj₂ explanation
...     | no _ with name ≟Text wireName obstruction
...       | yes _ = inj₂ obstruction
...       | no _ with name ≟Text wireName completion
...         | yes _ = inj₂ completion
...         | no _ = inj₁ (Validation.fault (Validation.key "kind" ∷ []) Validation.malformedInput
  "Use call, question, explanation, obstacle, or completion_claim. State the message explicitly.")

decodeBody : Kind → V.Object.View → Validation.Fault ⊎ Message
decodeBody invoke fields = requiredText "name" fields >>= λ name →
  requiredText "arguments_json" fields >>= λ args → inj₂ (call name args)
decodeBody question fields = V.required (toList "recipient") readAudience fields >>= λ recipient →
  requiredText "question" fields >>= λ questionText →
  requiredText "context" fields >>= λ context → inj₂ (ask recipient questionText context)
decodeBody explanation fields = requiredText "reasoning" fields >>= λ reasoning → inj₂ (explain reasoning)
decodeBody obstruction fields = V.required (toList "recipient") readAudience fields >>= λ recipient →
  requiredText "reason" fields >>= λ reason →
  requiredText "requested_remedy" fields >>= λ remedy → inj₂ (blocked recipient reason remedy)
decodeBody completion fields = requiredText "explanation" fields >>= λ conclusion → inj₂ (claim conclusion)

allowed : Kind → List Text
allowed kind = toList "kind" ∷ map (λ f → toList (Field.name f)) (layout kind)

decodeFields : V.Object.Fields → Validation.Fault ⊎ Message
decodeFields fields = requiredText "kind" (V.Object.normalize fields) >>= readKind >>= λ kind →
  Record.readRecord Objects.forbid Objects.rejectKnownRepeated (allowed kind)
    (decodeBody kind) (V.object fields)

decode : V.Value → Validation.Fault ⊎ Message
decode (V.object fields) = decodeFields fields
decode _ = inj₁ (Validation.fault [] Validation.malformedInput
  "Return a message object with an explicit kind and its required fields.")

-- Schema generation shares the same capability inventory and field layout.
object : List (String × V.Value) → V.Value
object fields = V.object (map (λ { (key , value) → toList key , value }) fields)

fieldSchema : FieldType → V.Value
fieldSchema text = object (("type" , V.string (toList "string")) ∷ [])
fieldSchema audience = object (("type" , V.string (toList "string")) ∷
  ("enum" , V.array (V.string (audienceName host) ∷ V.string (audienceName user) ∷ [])) ∷ [])

branchSchema : Kind → V.Value
branchSchema kind = object
  (("type" , V.string (toList "object")) ∷
   ("additionalProperties" , V.boolean false) ∷
   ("properties" , object (("kind" , object (("type" , V.string (toList "string")) ∷
       ("enum" , V.array (V.string (wireName kind) ∷ [])) ∷ [])) ∷
       map (λ f → Field.name f , fieldSchema (Field.type f)) (layout kind))) ∷
   ("required" , V.array (map V.string (allowed kind))) ∷ [])

messageSchema : V.Value
messageSchema = object (("type" , V.string (toList "object")) ∷
  ("anyOf" , V.array (map branchSchema kinds)) ∷ [])

-- Preserve multi-call responses and message ordering. A response contains
-- something to communicate; an empty batch cannot stand for completion.
record Response : Set where
  constructor messages
  field first : Message; rest : List Message

contents : Response → List Message
contents (messages first rest) = first ∷ rest

responseSchema : V.Value
responseSchema = object
  (("type" , V.string (toList "object")) ∷
   ("additionalProperties" , V.boolean false) ∷
   ("required" , V.array (V.string (toList "message") ∷
     V.string (toList "following_messages") ∷ [])) ∷
   ("properties" , object (("message" , messageSchema) ∷
     ("following_messages" , object
       (("type" , V.string (toList "array")) ∷ ("items" , messageSchema) ∷ [])) ∷ [])) ∷ [])

encodeResponse : Response → V.Value
encodeResponse response = object
  (("message" , encode (Response.first response)) ∷
   ("following_messages" , V.array (map encode (Response.rest response))) ∷ [])

decodeResponse : V.Value → Validation.Fault ⊎ Response
decodeResponse = Record.readRecord Objects.forbid Objects.rejectKnownRepeated
  (toList "message" ∷ toList "following_messages" ∷ [])
  (λ fields → V.required (toList "message") decode fields >>= λ first →
    V.required (toList "following_messages") (Record.readArray decode) fields >>= λ rest →
    inj₂ (messages first rest))

-- The generated schema's required names, value types and recipient enums
-- also constrain the encoder. Codec round-tripping alone would allow an
-- encoder to use a representation that its declared schema cannot carry.
data Fits : List Field → List (Text × V.Value) → Set where
  empty : Fits [] []
  textual : ∀ name value {rest actual} → Fits rest actual →
    Fits (slot name text ∷ rest) (pair name value ∷ actual)
  addressed : ∀ name recipient {rest actual} → Fits rest actual →
    Fits (slot name audience ∷ rest) (pair name (audienceName recipient) ∷ actual)

data Conforms (kind : Kind) : V.Value → Set where
  shaped : ∀ fields → Fits (layout kind) fields →
    Conforms kind (V.object (pair "kind" (wireName kind) ∷ fields))

encodingFitsSchema : ∀ message → Conforms (kindOf message) (encode message)
encodingFitsSchema (call name args) = shaped _ (textual _ _ (textual _ _ empty))
encodingFitsSchema (ask recipient questionText context) =
  shaped _ (addressed _ recipient (textual _ _ (textual _ _ empty)))
encodingFitsSchema (explain reasoning) = shaped _ (textual _ _ empty)
encodingFitsSchema (blocked recipient reason remedy) =
  shaped _ (addressed _ recipient (textual _ _ (textual _ _ empty)))
encodingFitsSchema (claim conclusion) = shaped _ (textual _ _ empty)

-- An instruction cannot require an unnamed, unrepresentable response.
instruction : Kind → Text
instruction invoke = toList "Request tools using call with name and arguments_json. The application executes the call and returns its result."
instruction question = toList "When information or a decision is needed, send question with its context and recipient. The application obtains an answer and returns it."
instruction explanation = toList "Use explanation to communicate reasoning. An explanation keeps the investigation open."
instruction obstruction = toList "Use obstacle to explain what prevents progress, who can address it, and the requested remedy. The application owns the continuation."
instruction completion = toList "Use completion_claim to explain why the task is finished. The application checks its completion condition."

instructions : List Text
instructions = map instruction kinds

-- Both laws range over all messages and unrestricted content.
roundTrip : ∀ message → decode (encode message) ≡ inj₂ message
roundTrip (call name args) = refl
roundTrip (ask host questionText context) = refl
roundTrip (ask user questionText context) = refl
roundTrip (explain reasoning) = refl
roundTrip (blocked host reason remedy) = refl
roundTrip (blocked user reason remedy) = refl
roundTrip (claim conclusion) = refl

arrayRoundTrip : ∀ offset messages →
  Record.readElementsFrom offset decode (map encode messages) ≡ inj₂ messages
arrayRoundTrip offset [] = refl
arrayRoundTrip offset (message ∷ rest)
  rewrite roundTrip message | arrayRoundTrip (suc offset) rest = refl

responseRoundTrip : ∀ response → decodeResponse (encodeResponse response) ≡ inj₂ response
responseRoundTrip (messages first rest)
  rewrite roundTrip first | arrayRoundTrip zero rest = refl

sameDecoded : ∀ {left right : Message} → inj₂ {A = Validation.Fault} left ≡ inj₂ right → left ≡ right
sameDecoded refl = refl

encodingPreservesMeaning : ∀ left right → encode left ≡ encode right → left ≡ right
encodingPreservesMeaning left right same = sameDecoded
  (trans (sym (roundTrip left)) (trans (cong decode same) (roundTrip right)))

differentKindsRemainDistinct : ∀ left right →
  kindOf left ≢ kindOf right → encode left ≢ encode right
differentKindsRemainDistinct left right different same =
  different (cong kindOf (encodingPreservesMeaning left right same))

missingKindHasDiagnostic : ∀ fields →
  V.Object.normalize fields (toList "kind") ≡ nothing →
  Σ Validation.Fault (λ fault → decode (V.object fields) ≡ inj₁ fault)
missingKindHasDiagnostic fields absent rewrite absent = _ , refl

record Adapter : Set where
  field
    outgoing : Response → V.Value
    incoming : V.Value → Validation.Fault ⊎ Response
    declaredShape : V.Value
    shapeAgrees : declaredShape ≡ responseSchema
    wireFitsSchema : ∀ response → outgoing response ≡ encodeResponse response
    preservesMeaning : ∀ response → incoming (outgoing response) ≡ inj₂ response
    acceptsDeclaredMessages : ∀ raw response →
      incoming raw ≡ inj₂ response → decodeResponse raw ≡ inj₂ response

jsonAdapter : Adapter
jsonAdapter = record
  { outgoing = encodeResponse; incoming = decodeResponse; declaredShape = responseSchema
  ; shapeAgrees = refl; wireFitsSchema = λ response → refl; preservesMeaning = responseRoundTrip
  ; acceptsDeclaredMessages = λ raw response checked → checked }

instructionRepresentable : ∀ (adapter : Adapter) response →
  Adapter.incoming adapter (Adapter.outgoing adapter response) ≡ inj₂ response
instructionRepresentable = Adapter.preservesMeaning

record Prompt : Set where
  constructor prepared
  field adapter : Adapter; taskContext : Text

promptValue : Prompt → V.Value
promptValue prompt = object
  (("instructions" , V.array (map V.string instructions)) ∷
   ("task_context" , V.string (Prompt.taskContext prompt)) ∷
   ("response_schema" , Adapter.declaredShape (Prompt.adapter prompt)) ∷ [])

promptUsesCheckedSchema : ∀ adapter context →
  Adapter.declaredShape (Prompt.adapter (prepared adapter context)) ≡ responseSchema
promptUsesCheckedSchema adapter context = Adapter.shapeAgrees adapter

promptResponsePreservesMeaning : ∀ prompt response →
  Adapter.incoming (Prompt.adapter prompt)
    (Adapter.outgoing (Prompt.adapter prompt) response) ≡ inj₂ response
promptResponsePreservesMeaning prompt = Adapter.preservesMeaning (Prompt.adapter prompt)
```

The provider boundary must use an adapter satisfying this contract. The
dispatcher must handle every decoded message. Questions and obstacles keep
their explanation and recipient. A completion claim still requires the
application's independent completion evidence.
