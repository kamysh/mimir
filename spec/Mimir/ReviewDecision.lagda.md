# Deciding what an experience teaches

A review answers a single question. Given this observation, what may change
in shared memory, and why? A reasoned decision to change nothing is a valid
review. Silence, delegation and an unsupported claim of success are not.
The review subject is the stored observation, its project, source revision
and prior review revision. Re-read these before acting. A corrected observation
requires a new decision. An earlier decision remains in history.

## Who can do what

1. Mimir selects an eligible observation and supplies the recorded evidence,
   applicable saved answers, allowed evidence requests, required reply shape
   and the purpose of the decision. It owns identity, scope, revision checks,
   persistence and confirmation. The evaluator never has to arrange a save.
2. The evaluator can read permitted evidence, state a finding, or identify a
   **specific missing fact or decision** and explain why it matters. An
   unsupported optional claim should be omitted. Requests to operate Mimir,
   write the review or confirm a tool result are protocol errors even if
   addressed to a person. Never turn these into human questions.
3. Automatic assessment can propose a complete finding for ordinary review
   publication. Operator preparation can only return a draft. Only an explicit
   decision on a displayed draft permits operator publication. Neither path
   may infer consent from conversation, timeout, dismissal or a saved answer.
4. On either path validate the entire turn before dispatching even the first
   read. Reject malformed syntax, missing or unknown fields, wrong types,
   illegal combinations, foreign references, stale identities, invalid
   changes and unsupported operations. Give the evaluator the offending
   path, reason, expected form and original task. Allow one corrected reply
   to this failed turn. A different error on that correction does not reset
   the allowance. A valid read batch consumes the ordinary attempt budget.
5. On exhaustion return an explicit error with the last reason. Stop the
   attempt, release its resources and expose the failure locally. The
   observation remains pending. Do not immediately spin on the same failure.
   Continue other eligible work. A later fresh scheduling event can reconsider
   the observation. No invalid reply or part of it goes into the database,
   including as a diagnostic, repair case, answer, learning contribution or
   notification. Preserve any pre-existing hold and earlier committed work.
   This rule concerns rejected turns. A refusal from storage after admission
   requires the separate transaction and readback rules.

## Admissible turns

This is the application admission boundary. The broader
[conversation vocabulary](AgentInteraction.lagda.md) describes what can be
received, including old transcripts. Decodability grants no authority.
The following classification takes the results of field, scope and evidence
checks. Each rejected element retains its exact fault. The only successful
paths consume the complete list. A valid prefix has no effect on its own.

An isolated success may justify a reasoned decision to leave shared
beliefs unchanged.

Requiring a new lesson on every review increases output but
rewards unsupported generalization.

An apparently well formed question can still ask the wrong party. “Which log belongs
to this run?” may require a witness. “Will you save the review?” requests an
operation Mimir owns. A string tag alone could name either responsibility.
`Personal` has constructors for only the two that a person may discharge. A `Need`
must carry a witness as well as a question and an explanation.

```agda
{-# OPTIONS --safe #-}
module Mimir.ReviewDecision where

open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text; Nonblank)
open import Mimir.Validation using (Fault; fault; key; index; unsupportedCombination; missingEvidence)
import Mimir.ReviewObservation as O
import Mimir.ReviewSchema as R
import Mimir.JudgeTools as Tools
import Mimir.StructuredValue as V
import Mimir.AgentInteraction as A
import Mimir.StandardLibrary as Library
import Mimir.PublicEncoding as Encoding
import Mimir.JudgeScopedTools as Scoped
import Mimir.PublicRequest as Public
open import Data.Sum using (inj₂)
open import Data.String using (toList)

data Mode : Set where automatic preparation : Mode

data Responsibility : Set where
  supplyFact decideMeaning performSave verifyDelivery : Responsibility

data Personal : Responsibility → Set where
  missingFact : Personal supplyFact
  judgment : Personal decideMeaning

import Mimir.QuestionAdmission as Questions
import Data.Bool as Bool

declaredNeed : ∀ {r} → Personal r → A.NeedKind
declaredNeed missingFact = A.fact
declaredNeed judgment = A.decision

record Need : Set where
  field responsibility : Responsibility
        personal : Personal responsibility
        question context : Text
        asks : Nonblank question
        explains : Nonblank context
        directQuestion : Questions.accept (declaredNeed personal) question context ≡ Bool.true

```

A valid review for another incident would pass a shape check. Indexing `Finding` by
the pin makes that substitution a separate proof obligation. The review itself and
the evidence that it belongs here travel together.

```agda
record Finding (pin : O.Pin) : Set where
  field payload : R.Review
        valid : R.ReviewValid payload
        sameExperience : R.Review.experienceID payload ≡ O.Pin.identity pin
        sameRevision : R.Review.experienceRevision payload ≡ O.Pin.sourceRevision pin

```

## What the admission check needs from its caller

Words alone cannot prove that a person has the answer. A request for the
meaning of an ambiguous observation can belong to the person. Performing
a save and verifying delivery belong to Mimir even if the evaluator spells
the recipient correctly. The caller must establish which decision is
missing. Use [question admission](QuestionAdmission.lagda.md) to check the explicit declaration and its form. Whether the stated gap is truthful remains a semantic judgment. The text decoder checks structure
and cannot establish the intended meaning of arbitrary prose.

For example, “Please confirm that you saved it” could be a well-formed
question with context. A recipient check alone accepts it. A keyword ban
would also reject a real question about a past save described in the
observation. Classify the responsibility and reject delegation. Leave an
unclassifiable reply without effects and return the correction.

A read needs both a valid public request and a successful scope check against
the selected snapshot. A name on the permitted list cannot substitute for
either. The service can perform private verification reads before admission.
Only an admitted batch authorizes returning the requested evidence.

```agda
module Admission (pin : O.Pin) (conversion : Library.Contract)
  (format : Encoding.Formatting) where
  module Decode = Public.Decode conversion

  record Read : Set where
    field
      selected : O.Snapshot
      valid : O.SnapshotValid selected
      sameSubject : O.pinSnapshot selected ≡ pin
      operation : Tools.Query
      arguments : V.Value
      decoded : Public.Request
      acceptedArguments : Decode.readTool (Tools.queryOperation operation) arguments ≡ inj₂ decoded
      checks : List Scoped.P.Event
      admittedArguments : V.Value
      inScope : Scoped.P.Runs
        (Scoped.For.before conversion format selected (Tools.query operation) arguments)
        checks (inj₂ admittedArguments)

  data Part : Set where
    evidence : Read → Part
    assessment draft : Finding pin → Part
    question : A.Audience → Need → Part
    invalid : Fault → Part

  data Admitted : Mode → Set where
    consult : ∀ {mode} → Read → List Read → Admitted mode
    askPerson : ∀ {mode} → Need → Admitted mode
    publish : Finding pin → Maybe Need → Admitted automatic
    display : Finding pin → Admitted preparation

  data Result (mode : Mode) : Set where
    accept : Admitted mode → Result mode
    refuse : Fault → Result mode

  wrong : ∀ {m} → ℕ → Result m
  wrong zero = refuse (fault (key "message" ∷ key "kind" ∷ []) unsupportedCombination
    "Return the requested finding, evidence reads, or a specific human question.")
  wrong (suc n) = refuse (fault (key "following_messages" ∷ index n ∷ key "kind" ∷ [])
    unsupportedCombination "This message cannot follow the previous one.")

  reads : ∀ {m} → ℕ → Read → List Part → Result m
  reads n r [] = accept (consult r [])
  reads n r (invalid f ∷ _) = refuse f
  reads {m} n r (evidence next ∷ rest) with reads {m} (suc n) next rest
  ... | accept (consult first more) = accept (consult r (first ∷ more))
  ... | refuse f = refuse f
  ... | _ = wrong n
  reads n r (_ ∷ _) = wrong n

  shape : (m : Mode) → List Part → Result m
  shape _ [] = refuse (fault (key "message" ∷ []) missingEvidence "A reply is required.")
  shape _ (invalid f ∷ _) = refuse f
  shape _ (evidence r ∷ rest) = reads 1 r rest
  shape _ (question A.user q ∷ []) = accept (askPerson q)
  shape automatic (assessment a ∷ []) = accept (publish a nothing)
  shape automatic (assessment a ∷ question A.user q ∷ []) = accept (publish a (just q))
  shape automatic (assessment a ∷ question A.user q ∷ _ ∷ _) = wrong 2
  shape preparation (draft a ∷ []) = accept (display a)
  shape _ (_ ∷ invalid f ∷ _) = refuse f
  shape _ (_ ∷ _ ∷ _) = wrong 1
  shape _ (_ ∷ []) = wrong 0

  firstError : List Part → Maybe Fault
  firstError [] = nothing
  firstError (invalid f ∷ rest) = just f
  firstError (_ ∷ rest) = firstError rest

  admit : (m : Mode) → List Part → Result m
  admit m parts with firstError parts
  ... | just f = refuse f
  ... | nothing = shape m parts

  data Chance : Set where first correction : Chance
  data Outcome (m : Mode) : Set where
    perform : Admitted m → Outcome m
    explainFault : Fault → Outcome m
    stopWithError : Fault → Outcome m

  respond : ∀ {m} → Chance → Result m → Outcome m
  respond _ (accept action) = perform action
  respond first (refuse f) = explainFault f
  respond correction (refuse f) = stopWithError f

  -- There is no writer continuation on either refusal path.
  database : ∀ {m} {Store : Set} → (Admitted m → Store → Store) →
    Outcome m → Store → Store
  database execute (perform action) = execute action
  database _ (explainFault _) s = s
  database _ (stopWithError _) s = s

  rejectionPreservesDatabase : ∀ {m} {Store : Set} (execute : Admitted m → Store → Store)
    chance f s → database execute (respond chance (refuse f)) s ≡ s
  rejectionPreservesDatabase execute first f s = refl
  rejectionPreservesDatabase execute correction f s = refl
```

## Why even the last element matters

Suppose a finding is followed by a question whose context is missing.
Saving the finding first would require deciding whether to retract it,
and the question might never reach the person. Validate every element
before granting any effect. Report the first field failure in order. Check combinations only after the individual fields pass. This
requires keeping a whole turn available, but avoids a compensating write.

The law below quantifies over every prefix, suffix, fault, mode, correction
state and database. The prefix can itself contain a fault. The argument
does not assume that executing an accepted action would be harmless.

A useful adversarial example puts the malformed element last. The `later`
constructor carries its error through a valid prefix. `noPartialExecution` then
rules out dispatch of that prefix. Checking only the first element would be cheaper
on long lists but could never justify this conclusion about the entire turn.

```agda
  data HasError : List Part → Set where
    found : ∀ f rest → HasError (invalid f ∷ rest)
    later : ∀ part {rest} → HasError rest → HasError (part ∷ rest)

  occurs : ∀ prefix f suffix → HasError (prefix ++ invalid f ∷ suffix)
  occurs [] f suffix = found f suffix
  occurs (x ∷ xs) f suffix = later x (occurs xs f suffix)

  open import Data.Product using (Σ; _,_)

  detected : ∀ {parts} → HasError parts → Σ Fault (λ f → firstError parts ≡ just f)
  detected (found f _) = f , refl
  detected (later (invalid f) _) = f , refl
  detected (later (evidence _) rest) = detected rest
  detected (later (assessment _) rest) = detected rest
  detected (later (draft _) rest) = detected rest
  detected (later (question _ _) rest) = detected rest

  noPartialExecution : ∀ m {Store : Set} (execute : Admitted m → Store → Store)
    chance prefix f suffix s →
    database execute (respond chance (admit m (prefix ++ invalid f ∷ suffix))) s ≡ s
  noPartialExecution m execute chance prefix f suffix s with detected (occurs prefix f suffix)
  ... | reason , proof rewrite proof = rejectionPreservesDatabase execute chance reason s
```

## Effects and subsequent work

* Evidence reads use [scoped requests](JudgeScopedTools.lagda.md). Preserve order
  and return results to the same attempt. No mutation or change of subject.
* A genuine need pauses only that subject. A durable unattended question
  receives its own identity. A live draft discussion stays provisional.
  Answering one question cannot answer another, including a later question
  about the same source. An obstacle is never a new question.
* A finding passes the [review transaction](ReviewRecord.lagda.md) with
  the pinned prior review revision. The optional follow-up is distinct from
  the decision. Do not announce a saved review until readback. Do not drop
  a valid follow-up on confirmation. If the subject changed, retire both.
  If the outcome is unknown, re-read before repeating either operation.
* A draft passes to [operator recovery](OperatorRecovery.lagda.md).
  A proposal and a question cannot share a preparation turn.
* An error contains a useful correction or an explicit next action. No
  action asks a person to provide transport syntax. A model or infrastructure
  outage uses [service recovery](JudgeHostProtocol.lagda.md) separately.

## Representation obligations

All transports must preserve the same decision. In the JSON binding the
envelope has exactly `message` and ordered `following_messages`. Each message
has a `kind` and only its declared fields. Require nonblank explanatory text.

| Meaning | Binding |
| --- | --- |
| Automatic finding | `review` with `rationale` and `changes_json`. Decode the latter as a single object, allowing an empty object. Forbid identity, source revision, expected review revision, reviewer and repeated rationale inside it. Assemble those fields from the pin, application actor and outer rationale. Validate the entire assembled review. |
| Draft | A single `call` to `prepare_review` with validated `arguments_json`. Check the same identity and both revisions. No publication tool is available. |
| Evidence | One or more `call` messages with `name` and object-encoded `arguments_json`. Check allowed names, required keys, types, limits and scope of every request. |
| Human input | `question` with `recipient=user`, `need` set to `missing_fact` or `decision`, `question` and `context`. |
| Refusal | A host recipient, progress explanation, completion claim, direct save call, malformed object or unknown kind supplies no admissible act. State what the evaluator must return and which field failed. |

The application supplies the actor for publication. The authenticated
review submission operation remains available to callers authorized by
the learning contract. It is never an instruction for the evaluator to
call itself. The same admission rules bind every provider.
