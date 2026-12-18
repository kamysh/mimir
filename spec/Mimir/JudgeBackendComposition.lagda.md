# How does a worker hand responsibility back?

Keep the provider reply connected to the request that produced it. A successful
process exit without a decision cannot supply a finding for the service.

A worker exits successfully with no finding. The caller still lacks
a decision to save.

Using the exit code alone avoids parsing but mistakes process
success for completed work.

A harness and a direct provider can report the same finding through different
mechanisms. Duplicating the conversation rules in the two clients would allow
correction and cancellation to drift apart. `interpret` handles the provider
representation and `BackendState` records the backend being used.

```agda
{-# OPTIONS --safe #-}
-- Judge effects are related to the calling service and to the lifetime of its
-- tool client. A model provider's internal protocol is an external dependency.
module Mimir.JudgeBackendComposition where

open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Mimir.StandardLibrary as Conversion
import Mimir.PublicEncoding as Encoding
import Mimir.JudgeConfiguration as Config
import Mimir.JudgeRevision as Revision
import Mimir.JudgeServiceBinding as Service
import Mimir.JudgeScopedTools as Scoped
import Mimir.ToolCatalog as Catalog
import Mimir.ApplicationProtocol as Application
import Mimir.ReviewObservation as Observation
import Mimir.StructuredValue as V
import Mimir.Text as Text
open import Data.String using (toList)
import Mimir.JudgeMcpLifecycle as Client
import Mimir.AgentInteraction as Interaction
import Mimir.JudgeRevisionPolicy as Recovery

-- Captured provider output is decoded by the application's contract before
-- it becomes a dispatcher answer. An adapter cannot invent a successful
-- semantic answer independently of its received representation.
data ProviderResponse : Set where
  output : V.Value → ProviderResponse
  requestFailed adapterUnavailable : Revision.Error → ProviderResponse
  waiting : Revision.Error → Recovery.Signal → ProviderResponse

interpret : ProviderResponse → Revision.Answer
interpret (output raw) with Interaction.decodeResponse raw in checked
... | inj₁ failure = Revision.invalidResponse raw failure checked
... | inj₂ message = Revision.response raw message checked
interpret (requestFailed failure) = Revision.backendError failure
interpret (adapterUnavailable failure) = Revision.backendUnavailable failure
interpret (waiting failure signal) = Revision.providerWaiting failure signal

data BackendState : Set where
  harness : BackendState
  api : Config.Provider → BackendState
  unavailable : BackendState

module Bound (conversion : Conversion.Contract) (format : Encoding.Formatting)
  (display : Revision.Display) (environment : Application.Environment) (errors : Service.Display)
  (selected : Observation.Snapshot) where
  module T = Revision.Run conversion format display selected
  private
    module S = Service.Bind conversion format display errors environment

  data Ordinary : T.Effect → Set where
    clock : Ordinary T.clock
    question : ∀ recipient question context → Ordinary (T.answerQuestion recipient question context)
    explanation : ∀ reasoning → Ordinary (T.deliverExplanation reasoning)

  observation : Scoped.Failure ⊎ V.Value → Revision.Error ⊎ Maybe Observation.Snapshot
  observation (inj₁ failure) = inj₁ (T.scopedError failure)
  observation (inj₂ V.null) = inj₂ nothing
  observation (inj₂ value) with T.Scope.snapshot value
  ... | inj₁ failure = inj₁ (T.scopedError failure)
  ... | inj₂ selected = inj₂ (just selected)

```

An invocation can fail before spawn. Once a child exists, a response
or a failure can advance the harness only after that child's cleanup.
For instance an exit with unread output cannot double as a review.
Attaching cleanup to the invocation avoids guessing at shutdown whether
there was a process. API calls have no local child to reap.

```agda
  data Invocation : ProviderResponse → Set where
    failedToStart : ∀ failure → Invocation (requestFailed failure)
    noAdapter : ∀ failure → Invocation (adapterUnavailable failure)
    reaped : ∀ response child events →
      Client.Runs (Client.dropChild child) events (inj₂ tt) → Invocation response

  data Released : BackendState → Set where
    betweenInvocations : Released harness
    requestReleased : ∀ provider → Released (api provider)
    absentAdapter : Released unavailable

  data Receipt : BackendState → (effect : T.Effect) → T.Reply effect → BackendState → Set where
    harnessResult : ∀ last observed → Invocation observed → Receipt harness
      (T.nextModel T.interactionPrompt last) (interpret observed) harness
    apiResult : ∀ provider last observed → Receipt (api provider)
      (T.nextModel T.interactionPrompt last) (interpret observed) (api provider)
    unavailableResult : ∀ last → Receipt unavailable (T.nextModel T.interactionPrompt last)
      (Revision.backendUnavailable (Revision.error (toList "configured backend adapter is not installed") nothing)) unavailable
    serviceCall : ∀ before id tool args reply → S.Receipt id tool args reply →
      Receipt before (T.hostTool (Scoped.call tool args)) reply before
    serviceObservation : ∀ before id reply →
      S.Receipt id Catalog.getExperience (T.Scope.byID T.Scope.canonicalID) reply →
      Receipt before T.observe (observation reply) before
    backendReleased : ∀ before → Released before → Receipt before T.releaseBackend tt before
    toolStopped : ∀ before client events →
      (proof : Client.Runs (Client.dropClient client) events (inj₂ tt)) →
      Receipt before T.stopTool tt before
    ordinary : ∀ before effect reply → Ordinary effect → Receipt before effect reply before

```

A pure continuation can take a step without an outbound call. An external step must
account for an issued operation. Follow `traceIssued` and `runnerTrace` to see which
part of a backend run survives translation. The model starts with the provider
response supplied to it.

```agda
  data Trace : BackendState → T.State → List (Maybe T.P.Event) → BackendState → T.State → Set where
    empty : ∀ {backend state} → Trace backend state [] backend state
    internal : ∀ {backend before middle after final events} →
      T.next before ≡ T.internal middle → Trace backend middle events after final →
      Trace backend before (nothing ∷ events) after final
    external : ∀ {backend before effect continuation reply middle after final events} →
      T.next before ≡ T.external effect continuation → Receipt backend effect reply middle →
      Trace middle (continuation reply) events after final →
      Trace backend before (just (effect , reply) ∷ events) after final

  issued : ∀ {before effect reply after} → Receipt before effect reply after → List Client.Issued
  issued (serviceCall before id tool args reply receipt) = S.issued receipt ∷ []
  issued (serviceObservation before id reply receipt) = S.issued receipt ∷ []
  issued (backendReleased _ _) = []
  issued (toolStopped before ownedClient events proof) = Client.stoppedClient ownedClient events proof ∷ []
  issued (harnessResult _ _ _) = []
  issued (apiResult _ _ _) = []
  issued (unavailableResult _) = []
  issued (ordinary _ _ _ _) = []

  traceIssued : ∀ {backend before events after final} → Trace backend before events after final → List Client.Issued
  traceIssued empty = []
  traceIssued (internal next execution) = traceIssued execution
  traceIssued (external next receipt execution) = issued receipt ++ traceIssued execution

  runnerTrace : ∀ {backend before events after final} → Trace backend before events after final → T.Trace before events final
  runnerTrace empty = T.empty
  runnerTrace (internal next execution) = T.step (T.internalStep next) (runnerTrace execution)
  runnerTrace (external next receipt execution) = T.step (T.externalStep next _) (runnerTrace execution)
```
