# The agent interaction contract

The transport can represent a finding, ask for information, explain
its reasoning, describe an obstacle, or claim that its work is complete. Each
of these acts needs a distinct message and an application-owned continuation.
An empty list of tool calls supplies none of those meanings.

This module defines the conversation envelope. Tool arguments remain JSON
text for the ordinary application decoder. Questions, context, explanations
and proposed remedies are unrestricted text. The contract makes no prediction
about which conclusion an investigation will reach.

An agent can describe a proposed review without supplying the
decision needed to submit it.

Inferring intent from an explanation accepts more replies but can
authorize a change the agent never specified.

The evaluator and the host need a common vocabulary before they can disagree
usefully about a malformed reply. `Kind` names the alternatives. `Member` witnesses
that a chosen kind belongs to the advertised collection. Distinguishing the audience
from the kind of need lets the protocol express legacy dialogue without granting
every decoded message permission to create a case.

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
  invoke question explanation obstruction completion assessment : Kind

-- Every declared capability must appear in the response schema. Extending
-- Kind without extending the schema inventory leaves everyKind incomplete.
data Member (wanted : Kind) : List Kind → Set where
  here : ∀ rest → Member wanted (wanted ∷ rest)
  there : ∀ other {rest} → Member wanted rest → Member wanted (other ∷ rest)

kinds : List Kind
kinds = invoke ∷ question ∷ explanation ∷ obstruction ∷ completion ∷ assessment ∷ []

everyKind : ∀ kind → Member kind kinds
everyKind invoke = here _
everyKind question = there _ (here _)
everyKind explanation = there _ (there _ (here _))
everyKind obstruction = there _ (there _ (there _ (here _)))
everyKind completion = there _ (there _ (there _ (there _ (here _))))
everyKind assessment = there _ (there _ (there _ (there _ (there _ (here _)))))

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
    "Only user is a valid recipient for a new question.")

data NeedKind : Set where fact decision : NeedKind

needName : NeedKind → Text
needName fact = toList "missing_fact"
needName decision = toList "decision"

readNeed : V.Value → Validation.Fault ⊎ NeedKind
readNeed raw = V.asString raw >>= choose
  where
  choose : Text → Validation.Fault ⊎ NeedKind
  choose name with name ≟Text needName fact
  ... | yes _ = inj₂ fact
  ... | no _ with name ≟Text needName decision
  ...   | yes _ = inj₂ decision
  ...   | no _ = inj₁ (Validation.fault (Validation.key "need" ∷ []) Validation.malformedInput
    "Identify a missing_fact or decision.")

data Message : Set where
  call : (name argumentsJSON : Text) → Message
  ask : Audience → NeedKind → (questionText context : Text) → Message
  explain : (reasoning : Text) → Message
  blocked : Audience → (reason requestedRemedy : Text) → Message
  claim : (explanation : Text) → Message
  review : (rationale changesJSON : Text) → Message

kindOf : Message → Kind
kindOf (call _ _) = invoke
kindOf (ask _ _ _ _) = question
kindOf (explain _) = explanation
kindOf (blocked _ _ _) = obstruction
kindOf (claim _) = completion
kindOf (review _ _) = assessment

wireName : Kind → Text
wireName invoke = toList "call"
wireName question = toList "question"
wireName explanation = toList "explanation"
wireName obstruction = toList "obstacle"
wireName completion = toList "completion_claim"
wireName assessment = toList "review"

data FieldType : Set where text audience needField : FieldType
record Field : Set where
  constructor slot
  field name : String; type : FieldType

layout : Kind → List Field
layout invoke = slot "name" text ∷ slot "arguments_json" text ∷ []
layout question = slot "recipient" audience ∷ slot "need" needField ∷ slot "question" text ∷ slot "context" text ∷ []
layout explanation = slot "reasoning" text ∷ []
layout obstruction = slot "recipient" audience ∷ slot "reason" text ∷ slot "requested_remedy" text ∷ []
layout completion = slot "explanation" text ∷ []
layout assessment = slot "rationale" text ∷ slot "changes_json" text ∷ []

pair : String → Text → Text × V.Value
pair key value = toList key , V.string value

body : Message → List (Text × V.Value)
body (call name arguments) = pair "name" name ∷ pair "arguments_json" arguments ∷ []
body (ask recipient need questionText context) = pair "recipient" (audienceName recipient) ∷
  pair "need" (needName need) ∷ pair "question" questionText ∷ pair "context" context ∷ []
body (explain reasoning) = pair "reasoning" reasoning ∷ []
body (blocked recipient reason remedy) = pair "recipient" (audienceName recipient) ∷
  pair "reason" reason ∷ pair "requested_remedy" remedy ∷ []
body (claim conclusion) = pair "explanation" conclusion ∷ []
body (review why changes) = pair "rationale" why ∷ pair "changes_json" changes ∷ []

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
...         | no _ with name ≟Text wireName assessment
...           | yes _ = inj₂ assessment
...           | no _ = inj₁ (Validation.fault (Validation.key "kind" ∷ []) Validation.malformedInput
  "Return a review, an evidence request or a typed question for a person.")

decodeBody : Kind → V.Object.View → Validation.Fault ⊎ Message
decodeBody invoke fields = requiredText "name" fields >>= λ name →
  requiredText "arguments_json" fields >>= λ args → inj₂ (call name args)
decodeBody question fields = V.required (toList "recipient") readAudience fields >>= λ recipient →
  V.required (toList "need") readNeed fields >>= λ need →
  requiredText "question" fields >>= λ questionText →
  requiredText "context" fields >>= λ context → inj₂ (ask recipient need questionText context)
decodeBody explanation fields = requiredText "reasoning" fields >>= λ reasoning → inj₂ (explain reasoning)
decodeBody obstruction fields = V.required (toList "recipient") readAudience fields >>= λ recipient →
  requiredText "reason" fields >>= λ reason →
  requiredText "requested_remedy" fields >>= λ remedy → inj₂ (blocked recipient reason remedy)
decodeBody completion fields = requiredText "explanation" fields >>= λ conclusion → inj₂ (claim conclusion)

decodeBody assessment fields = requiredText "rationale" fields >>= λ why →
  requiredText "changes_json" fields >>= λ changes → inj₂ (review why changes)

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
fieldSchema needField = object (("type" , V.string (toList "string")) ∷
  ("enum" , V.array (V.string (needName fact) ∷ V.string (needName decision) ∷ [])) ∷ [])
fieldSchema audience = object (("type" , V.string (toList "string")) ∷
  ("enum" , V.array (V.string (audienceName host) ∷ V.string (audienceName user) ∷ [])) ∷ [])

branchWith : (FieldType → V.Value) → Kind → V.Value
branchWith describe kind = object
  (("type" , V.string (toList "object")) ∷
   ("additionalProperties" , V.boolean false) ∷
   ("properties" , object (("kind" , object (("type" , V.string (toList "string")) ∷
       ("enum" , V.array (V.string (wireName kind) ∷ [])) ∷ [])) ∷
       map (λ f → Field.name f , describe (Field.type f)) (layout kind))) ∷
   ("required" , V.array (map V.string (allowed kind))) ∷ [])

branchSchema : Kind → V.Value
branchSchema = branchWith fieldSchema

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

envelope : V.Value → V.Value → V.Value
envelope first following = object
  (("type" , V.string (toList "object")) ∷
   ("additionalProperties" , V.boolean false) ∷
   ("required" , V.array (V.string (toList "message") ∷
     V.string (toList "following_messages") ∷ [])) ∷
   ("properties" , object (("message" , first) ∷
     ("following_messages" , object
       (("type" , V.string (toList "array")) ∷ ("items" , following) ∷ [])) ∷ [])) ∷ [])

responseSchema : V.Value
responseSchema = envelope messageSchema messageSchema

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
```

A producer could emit an object that its own decoder accepts because both share a
mistaken field name. `Fits` and `Conforms` compare the values with a separate field
description. This makes agreement with the advertised shape an independent
requirement.

```agda
data Fits : List Field → List (Text × V.Value) → Set where
  empty : Fits [] []
  textual : ∀ name value {rest actual} → Fits rest actual →
    Fits (slot name text ∷ rest) (pair name value ∷ actual)
  identified : ∀ name need {rest actual} → Fits rest actual →
    Fits (slot name needField ∷ rest) (pair name (needName need) ∷ actual)
  addressed : ∀ name recipient {rest actual} → Fits rest actual →
    Fits (slot name audience ∷ rest) (pair name (audienceName recipient) ∷ actual)

data Conforms (kind : Kind) : V.Value → Set where
  shaped : ∀ fields → Fits (layout kind) fields →
    Conforms kind (V.object (pair "kind" (wireName kind) ∷ fields))

encodingFitsSchema : ∀ message → Conforms (kindOf message) (encode message)
encodingFitsSchema (call name args) = shaped _ (textual _ _ (textual _ _ empty))
encodingFitsSchema (ask recipient need questionText context) =
  shaped _ (addressed _ recipient (identified _ need (textual _ _ (textual _ _ empty))))
encodingFitsSchema (explain reasoning) = shaped _ (textual _ _ empty)
encodingFitsSchema (blocked recipient reason remedy) =
  shaped _ (addressed _ recipient (textual _ _ (textual _ _ empty)))
encodingFitsSchema (claim conclusion) = shaped _ (textual _ _ empty)
encodingFitsSchema (review why changes) = shaped _ (textual _ _ (textual _ _ empty))

-- An instruction cannot require an unnamed, unrepresentable response.
instruction : Kind → Text
instruction invoke = toList "Use call for evidence reads only. Give name and arguments_json. Do not request a save."
instruction question = toList "Set need to missing_fact or decision. Use Which, What, When, Where, Who, Why or Did for a missing fact. Use Which, What, Should or Would you like for a decision. Ask one direct question ending in ? and explain why the answer matters in context."
instruction explanation = toList "Put the explanation in rationale. A progress message is invalid."
instruction obstruction = toList "Obstacles are historical records only. Return a finding or identify the missing input in a question."
instruction completion = toList "A completion claim cannot replace the finding."
instruction assessment = toList "Return kind review with a nonblank rationale and changes_json containing one object encoded as text. Check credibility, scope and prior knowledge. Choose exactly one decision. For independent success or failure using the recorded pattern_id choose reinforce with evidence_index only. Never create a pattern for a linked use. For accept include one genuinely new candidate, for confirm or contradict one weighted existing-belief feedback entry. Cite evidence_index starting at zero for any change. For reject or duplicate send only decision. Mimir supplies identity and revisions. Send reads separately. Never ask a follow-up question."


-- Both laws range over all messages and unrestricted content.
roundTrip : ∀ message → decode (encode message) ≡ inj₂ message
roundTrip (call name args) = refl
roundTrip (ask host fact questionText context) = refl
roundTrip (ask host decision questionText context) = refl
roundTrip (ask user fact questionText context) = refl
roundTrip (ask user decision questionText context) = refl
roundTrip (explain reasoning) = refl
roundTrip (blocked host reason remedy) = refl
roundTrip (blocked user reason remedy) = refl
roundTrip (claim conclusion) = refl
roundTrip (review why changes) = refl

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

```

The record imposes obligations in both directions. Outgoing messages must have the
specified encoding and survive a round trip. An incoming value in the declared
language must also be understood. The first property by itself would allow an
adapter that rejects every message it did not generate.

```agda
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

```

## Give the evaluator only the choices it can use

Mimir needs to recognize a historical request for the host to act so it can
explain why a review stalled. Advertising that same request for a new turn
would invite the evaluator to repeat it. Keep the full reader vocabulary.
Generate a smaller request schema and matching instructions for the task.
Both use the same field names. Only a person can receive a new question.
Obstacles, progress and completion claims are unavailable in both modes.
For example, a passed check with no further action warrants a review with
a reason for each source and no invented candidate. An obstacle can express the same conclusion while forcing
someone to respond. Removing this redundant option keeps one path for
requesting human input. Require a need on new questions. The stored dialogue
keeps its original question and context. Reading an old case never treats it
as a newly admitted reply. A historical question without a need remains
readable in the case store but cannot be submitted as a new model message.

In automatic review, the evaluator can send a finding and a
question. In preparation it returns a single draft through the preparation
operation. Supplying the automatic instructions to both tasks could invite
an unintended save. Separate instructions cost an extra distinction at
prompt construction. Even a reply matching the field schema must pass
[whole-turn admission](ReviewDecision.lagda.md) for order, tool identity,
authority, nonblank text and validated changes.

An operator asking for a proposal has given a different instruction from a watcher
requesting an assessment. `Prompt` carries the purpose alongside the adapter and
context. `promptUsesCheckedSchema` connects the invitation to the wire contract.
`promptResponsePreservesMeaning` concerns the conversion of a response. A model’s
willingness to follow the invitation remains an empirical question.

```agda
data Purpose : Set where assess prepareDraft : Purpose

offered : Purpose → List Kind
offered assess = assessment ∷ invoke ∷ question ∷ []
offered prepareDraft = invoke ∷ question ∷ []

continuations : Purpose → List Kind
continuations assess = invoke ∷ question ∷ []
continuations prepareDraft = invoke ∷ []

liveField : FieldType → V.Value
liveField needField = fieldSchema needField
liveField text = fieldSchema text
liveField audience = object (("type" , V.string (toList "string")) ∷
  ("enum" , V.array (V.string (audienceName user) ∷ [])) ∷ [])

choices : List Kind → V.Value
choices options = object (("type" , V.string (toList "object")) ∷
  ("anyOf" , V.array (map (branchWith liveField) options)) ∷ [])

requestSchema : Purpose → V.Value
requestSchema purpose = envelope (choices (offered purpose)) (choices (continuations purpose))

guidance : Purpose → Kind → Text
guidance prepareDraft invoke = toList "Use call with name and arguments_json. Read evidence separately. To propose a draft call prepare_review alone. Explain evidence and uncertainty. A draft is never saved automatically."
guidance _ kind = instruction kind

directions : Purpose → List Text
directions purpose = toList "Return one object containing message and following_messages. Use an empty array when there are no following messages. Keep calls to read evidence separate from a finding. Never ask anyone to save or confirm a tool call." ∷
  map (guidance purpose) (offered purpose)

record Prompt : Set where
  constructor forTask
  field purpose : Purpose
        adapter : Adapter
        taskContext : Text

prepared : Adapter → Text → Prompt
prepared = forTask assess

promptValue : Prompt → V.Value
promptValue prompt = object
  (("instructions" , V.array (map V.string (directions (Prompt.purpose prompt)))) ∷
   ("task_context" , V.string (Prompt.taskContext prompt)) ∷
   ("response_schema" , requestSchema (Prompt.purpose prompt)) ∷ [])

offeredCanBeRead : ∀ purpose kind → Member kind (offered purpose) → Member kind kinds
offeredCanBeRead _ kind _ = everyKind kind

noObstacle : ∀ purpose → Member obstruction (offered purpose) → ⊥
noObstacle assess (there _ (there _ (there _ ())))
noObstacle prepareDraft (there _ (there _ ()))

onlyAutomaticFinding : ∀ purpose → Member assessment (offered purpose) → purpose ≡ assess
onlyAutomaticFinding assess _ = refl
onlyAutomaticFinding prepareDraft (there _ (there _ ()))

promptUsesCheckedSchema : ∀ prompt → Adapter.declaredShape (Prompt.adapter prompt) ≡ responseSchema
promptUsesCheckedSchema prompt = Adapter.shapeAgrees (Prompt.adapter prompt)

promptResponsePreservesMeaning : ∀ prompt response →
  Adapter.incoming (Prompt.adapter prompt)
    (Adapter.outgoing (Prompt.adapter prompt) response) ≡ inj₂ response
promptResponsePreservesMeaning prompt = Adapter.preservesMeaning (Prompt.adapter prompt)
```

The provider must use the task-specific instructions and request schema.
The adapter can also identify broader historical messages for error reporting.
A completion claim is refused. Mimir establishes the status of a possibly
saved review by reading it back independently.
