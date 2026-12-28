# What an application action is allowed to change

Mimir helps a person or an agent decide what to trust, what to try, what
happened and which earlier conclusions need correction. Begin with that
purpose. A surface can offer fewer actions than the application allows.
It cannot introduce an additional effect. A workflow is specified only
when we can identify its subject, authority, inputs, outcomes, recovery
and the next decision available to each participant.

## Learn from work

1. **Recall.** Select a project and describe the situation. Return eligible
   beliefs, supporting passages, relevant procedures, observed outcomes and
   the availability of search. An empty result means no eligible match under
   those conditions. A failed lookup cannot justify that conclusion.
2. **Act outside memory.** The caller chooses an approach. Only the caller
   can report what was actually tried. Capture the action, context, outcome,
   evidence and references to knowledge actually used. Return a durable
   identity and source revision. Later correction uses that identity.
3. **Assess.** A pending observation can be judged when the source is current
   and the reviewer has authority. Retrieve permitted evidence. Propose only
   claims supported by that evidence. A review can record uncertainty or
   explain why nothing new should be learned. A procedure is a course of
   action. A belief is a claim. Neither substitutes for the other.
4. **Publish.** Validate the entire change. Reserve identities, resolve
   references and prepare required evidence before exposing the result.
   Replace the previous active contributions, links and assessments as a
   unit. Retain the earlier versions for history. Report the actual saved
   revision. Refuse stale changes and identify which revision to reread.
5. **Reconsider.** A new observation creates new work. A correction to
   the same observation changes which evidence is current. Review that
   revision afresh. Read history to explain why the current view differs.
   A stored conclusion can leave retrieval through explicit supersession,
   retirement under policy or deletion. These operations have different
   consequences for history.

A team looks up a deployment procedure but never runs it.
That lookup changes no success count. Later they try it and record a
timeout. Correcting the timeout to an observed failure changes the same
incident. A review can now limit the procedure to smaller deployments.
The first lookup still contributes nothing.

Deriving lessons immediately from search activity gives
fast feedback at the cost of inventing use. Rewriting the original observation
in place makes reads cheap but loses the reason for a reversal. Separate
observations, decisions and current contributions require more storage and
allow a reader to reconstruct what changed.

## Maintain independent knowledge

A directly supplied belief needs an independent origin and supporting
passage. A document replacement changes the searchable passages. It
does not itself assert the truth of a claim. Citing a passage and weighting
its contribution are separate choices. Causal projection answers a hypothetical
question. Recomputing a belief, decaying it and retiring it are explicit
changes. A user asking for a projection authorizes none of them.

A handbook says a deployment requires approval. Indexing its
replacement makes the updated paragraph searchable. Reading it, citing it
with zero weight, adding supporting evidence and deleting an obsolete claim
have four different effects. A request to forget the project removes owned
knowledge and dependent links while preserving other projects.

Automatically asserting every similar passage would reduce
manual linking but treat similarity as evidence. Requiring a separate
decision costs an extra action and makes the origin and weight inspectable.

## Authority of an operation

The first formal decision separates observations of state from requests
that may change it. Classifying a request as a change only permits entering
the corresponding guarded operation. It grants no general write permission.
The distinction concerns business data. Startup, private operational logs
and delivery of the result have their own contracts.

A caller reading a lesson and one replacing it may supply exactly the same
identifier. The identifier alone cannot determine which effects to permit. `Inquiry`
and `Change` classify the business purpose before `purpose` associates individual
requests with it. This makes an additional way of expressing an existing request
cheap, while a genuinely new effect needs a place in the classification.

```agda
{-# OPTIONS --safe #-}
module Mimir.ApplicationBehavior where

open import Data.List using (List)
open import Data.Sum using (inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Mimir.ApplicationProtocol as Protocol
import Mimir.DatabaseTransaction as DB
open import Data.Product using (proj₂)
import Mimir.ApplicationStore as Store
import Mimir.PublicRequest as P
import Mimir.GraphMutationProtocol as Graph
import Mimir.GraphReadProtocol as Read
import Mimir.GraphDeletion as Delete
import Mimir.InferenceProtocol as Inference
import Mimir.LearningOperations as Learning
import Mimir.LearningQueryProtocol as Query
import Mimir.StandardLibrary as Library
import Mimir.ToolCatalog as Tool
import Mimir.StructuredValue as V
import Mimir.CLI as CLI

data Inquiry : Set where
  inspectKnowledge explainClaim findBeliefs findProcedures inspectConflict
    inspectSupport searchDocument predict inspectExperience inspectReview
    viewHistory inspectAssessment pendingWork compatibility inventory : Inquiry

data Change : Set where
  assertClaim addProcedure relate removeClaim removeProcedure forgetProject
    reconsider age retire linkEvidence unlinkEvidence indexDocument clearIndex
    recordObservation publishJudgment restoreSearch : Change

data Purpose : Set where
  observe : Inquiry → Purpose
  change : Change → Purpose

purpose : P.Request → Purpose
purpose (P.mutation (Graph.belief _ _ _ _ _ _ _)) = change assertClaim
purpose (P.mutation (Graph.patternNode _ _ _ _)) = change addProcedure
purpose (P.mutation (Graph.edge _ _ _ _)) = change relate
purpose (P.read (Read.getBelief _)) = observe inspectKnowledge
purpose (P.read (Read.getPattern _)) = observe inspectKnowledge
purpose (P.read (Read.listBeliefs _ _)) = observe inspectKnowledge
purpose (P.read (Read.beliefPage _ _ _ _)) = observe inspectKnowledge
purpose (P.read (Read.listPatterns _)) = observe inspectKnowledge
purpose (P.read (Read.explain _ _ _)) = observe explainClaim
purpose (P.read Read.stats) = observe inventory
purpose (P.delete Delete.belief _) = change removeClaim
purpose (P.delete Delete.patternNode _) = change removeProcedure
purpose (P.deleteProject _) = change forgetProject
purpose (P.inference (Inference.propagate _)) = change reconsider
purpose (P.inference (Inference.intervention _ _)) = observe predict
purpose (P.inference (Inference.decay _ _)) = change age
purpose (P.inference (Inference.contradictions _)) = observe inspectConflict
purpose (P.inference (Inference.sweep _ _ _)) = change retire
purpose (P.inference (Inference.sweepHours _ _ _)) = change retire
purpose (P.sweepConfigured _ _) = change retire
purpose (P.relevant _ _ _ _ _ _) = observe findBeliefs
purpose (P.addEvidence _ _ _) = change linkEvidence
purpose (P.removeEvidence _ _) = change unlinkEvidence
purpose (P.evidence _) = observe inspectSupport
purpose (P.loadDocument _ _) = change indexDocument
purpose (P.queryDocument _ _ _) = observe searchDocument
purpose (P.clearDocument _) = change clearIndex
purpose (P.learning (Learning.createExperience _)) = change recordObservation
purpose (P.learning (Learning.recordExperience _ _)) = change recordObservation
purpose (P.learning (Learning.reviewExperience _ _)) = change publishJudgment
purpose (P.learningQuery (Query.experience _)) = observe inspectExperience
purpose (P.learningQuery (Query.currentReview _)) = observe inspectReview
purpose (P.learningQuery (Query.history _)) = observe viewHistory
purpose (P.learningQuery (Query.pending _ _ _)) = observe pendingWork
purpose (P.learningQuery (Query.score _)) = observe inspectAssessment
purpose (P.learningQuery (Query.assessmentHistory _ _ _)) = observe inspectAssessment
purpose (P.learningContext _ _ _) = observe findProcedures
purpose P.capabilities = observe compatibility
purpose P.reembed = change restoreSearch

-- The frame is the work attributable to this operation. Concurrent actors
-- have their own transitions. A read can see their effects without causing them.
```

A read can return different information when the world changes underneath it. The
property we need of the read itself is that it leaves the protected state alone.
Look at the world parameters of `Frame` and the evidence demanded by `Execution` to
see which changes are permitted. The source of that evidence remains a separate
obligation.

Consider a review that adds both a belief and the passage supporting
it. Publishing the belief alone would still be an atomic database
transaction. `learningAtomic` therefore extracts the specific application
plan, including the prepared evidence, from every permitted learning
commit step. `learningCompletion` uses the very same reply and pair of
worlds. An abort must leave the earlier world intact. Losing the reply
gives neither receipt and must go through recovery.

```agda
data Frame (before : Store.World) : Purpose → Store.World → Set where
  unchanged : ∀ q → Frame before (observe q) before
  governed : ∀ c after → Frame before (change c) after

module Execution (environment : Protocol.Environment) where
  module A = Protocol.Run environment

  learningAtomic : ∀ {q tx proposed value materials state reply before after} →
    A.RequestStep (A.learningCommitEffect q tx proposed value materials) state reply before after →
    DB.Atomic before (A.LearningRecovery.Commit.intended q tx proposed value materials before)
      (A.Learn.T.receipt q reply) after
  learningAtomic (A.underRequest step) = learningAtomic step
  learningAtomic {q} {reply = A.Learn.T.committed} (A.learningCommitStep proof) = proj₂ proof
  learningAtomic {q} {reply = A.Learn.T.aborted error} (A.learningCommitStep refl) = DB.abortedNone

  learningCompletion : ∀ {q tx proposed value materials state reply before after} →
    A.RequestStep (A.learningCommitEffect q tx proposed value materials) state reply before after →
    DB.Completion (A.LearningRecovery.Commit.intended q tx proposed value materials)
  learningCompletion {q} {reply = actual} {before = old} {after = new} step =
    record { before = old ; published = new ; receipt = A.Learn.T.receipt q actual
           ; atomicity = learningAtomic step }

  record Behavior (request : P.Request) (before : Store.World)
    (events : List A.Event) (after : Store.World) (outcome : A.Result) : Set where
    field
      permitted : A.GuardedRuns (A.start request) before events after outcome
      effects : Frame before (purpose request) after

  readsPreserveKnowledge : ∀ request before events after result inquiry →
    purpose request ≡ observe inquiry →
    Behavior request before events after result → before ≡ after
  readsPreserveKnowledge request before events after result inquiry eq run =
    readFrame (Behavior.effects run) eq
    where
    readFrame : ∀ {x p y} → Frame x p y → p ≡ observe inquiry → x ≡ y
    readFrame (unchanged _) _ = refl
    readFrame (governed _ _) ()

  followsApplication : ∀ {request before events after result} →
    Behavior request before events after result → A.Runs (A.start request) events result
  followsApplication run = A.guardedExecution (Behavior.permitted run)
```

## The same decision through different interfaces

A caller can supply a command or a structured request. Its decoder must
produce the same meaning as the intended operation. A rejected input receives
field guidance and no business execution. A local control may also inspect
or change configuration, request contextual help, or ask the review owner to
act. Those permissions cannot be used as a second way to write knowledge.

Asking for a causal projection from two clients with the same
subject and assumed value authorizes the same read. Rendering a table in
one client or returning structured rows in another cannot authorize storing
the projected probabilities.

Granting authority from the name of a command is convenient
but misses a decoder that swaps identifiers or selects the wrong request.
Requiring evidence of the decoded request and its guarded run makes such a
mismatch visible. It also means each new entry point needs a binding.

```agda
module Binding (conversion : Library.Contract) where
  module Decode = P.Decode conversion
  data Source : P.Request → Set where
    local : ∀ command request → CLI.request conversion command ≡ inj₂ request → Source request
    remote : ∀ tool value request → Decode.readTool tool value ≡ inj₂ request → Source request

  authority : ∀ {request} → Source request → Purpose
  authority {request} _ = purpose request

  sameMeaning : ∀ {request} (left right : Source request) →
    authority left ≡ authority right
  sameMeaning _ _ = refl

```

Starting a watcher has operational consequences even if no belief changes. Calling
every such action a query would hide that responsibility. `control` assigns
administrative commands their own purposes, including the distinction between
investigating a case and attempting recovery.

```agda
data Control : Set where
  establish inspectSettings upgradeSettings verifyJudge watchWork
    inspectProgress investigate inspectAttempt manageReminders recover supplyContext
    checkWorking chooseProject : Control
  business : CLI.ServiceCommand → Control
  sessionStart : CLI.AgentClient → CLI.ReminderAction → Control

control : CLI.Command → Control
control (CLI.init _) = establish
control (CLI.integration client action) = sessionStart client action
control (CLI.configuration (CLI.check _)) = inspectSettings
control (CLI.configuration (CLI.upgrade _ _)) = upgradeSettings
control (CLI.service command) = business command
control CLI.reembed = business CLI.reembedMissing
control (CLI.hook CLI.prompt) = supplyContext
control (CLI.hook CLI.pretooluse) = supplyContext
control (CLI.hook (CLI.stop _)) = checkWorking
control (CLI.hook (CLI.setProject _)) = chooseProject
control (CLI.judge (CLI.checkConfig _)) = verifyJudge
control (CLI.judge (CLI.watch _ _)) = watchWork
control (CLI.judge (CLI.status _ _)) = inspectProgress
control (CLI.judge (CLI.diagnostics _ _ _ _ _)) = inspectAttempt
control (CLI.judge (CLI.reminderHold _ _ _ _)) = manageReminders
control (CLI.judge (CLI.diagnose _ _)) = investigate
control (CLI.judge (CLI.repair _ _ _ _ _)) = recover
```
