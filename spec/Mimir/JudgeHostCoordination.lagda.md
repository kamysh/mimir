# Who can admit a command during a running review?

The server incarnation distinguishes a new owner from the old one at the same
address. After a restart, a delayed command addressed to the former owner must be
refused.

A delayed command addressed to the previous server cannot rely on a
reused socket address.

Checking the address alone saves a field but confuses two
successive owners.

A second terminal may point at another project on the same machine. Starting a
private watcher for it would make a second queue owner. Forwarding blindly could
repair the wrong project. `Endpoint` represents the machine owner separately from
its scope, and `route` needs a comparison for an existing owner.

```agda
{-# OPTIONS --safe #-}
-- One instance models the single judge endpoint for a machine.
module Mimir.JudgeHostCoordination where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer using (ℤ)
open import Data.Nat using (ℕ; suc)
open import Mimir.UUIDGroups using (UUID)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (Dec; yes; no)
open import Mimir.Validation using (Fault)
import Mimir.JudgeCoordinator as Coordinator
import Mimir.JudgeConfiguration as Config
import Data.Fin as Fin
import Data.Nat as Nat
import Mimir.WatchDecisions as Watch
import Mimir.PendingSelection as Selection
import Mimir.ReviewObservation as O

data Work : Set where
  inspectRepair : UUID → ℤ → Work
  retry answer releaseHold replaceReview : O.Pin → Work

data RepairFor : Work → O.Pin → Set where
  retryFor : ∀ {pin} → RepairFor (retry pin) pin
  answerFor : ∀ {pin} → RepairFor (answer pin) pin
  releaseFor : ∀ {pin} → RepairFor (releaseHold pin) pin
  replacementFor : ∀ {pin} → RepairFor (replaceReview pin) pin

data Command : Set where
  watch : Command
  execute : Work → Command

data Route : Set where
  unavailable alreadyWatching stopping wrongScope : Route
  start forward : ℕ → Route

data LifecycleEvent : Set where
  invoked : Command → LifecycleEvent
  beginShutdown drained exited : LifecycleEvent

-- The machine endpoint is independent of scope. The chosen server's scope
-- includes its state directory, database identity and project. Requests carry
-- scope evidence without including database credentials.
module For (Scope : Set) (equal : (x y : Scope) → Dec (x ≡ y)) where
```

Follow a repair request through the lifetime of a watcher. While the endpoint is
vacant, only a watch command can start a server. A live owner forwards work in the
matching scope and refuses other scopes. Once draining begins, the old owner refuses
all new work but still prevents a second watcher from starting. Treating that
interval as a vacancy would let two owners act during shutdown. `Accepted` ties the
work to the live generation so an old message cannot cross a restart.

```agda
  data Endpoint : Set where
    vacant : ℕ → Endpoint
    live draining : ℕ → Scope → Endpoint

  route : Endpoint → Scope → Command → Route
  route (vacant next) requested watch = start next
  route (vacant next) requested (execute work) = unavailable
  route (live owner scope) requested watch = alreadyWatching
  route (live owner scope) requested (execute work) with equal scope requested
  ... | yes _ = forward owner
  ... | no _ = wrongScope
  route (draining owner scope) requested watch = alreadyWatching
  route (draining owner scope) requested (execute work) = stopping

  noServerRefusesAllWork : ∀ next requested work →
    route (vacant next) requested (execute work) ≡ unavailable
  noServerRefusesAllWork next requested work = refl

  duplicateWatchRefusedForEveryScope : ∀ owner scope requested →
    route (live owner scope) requested watch ≡ alreadyWatching ×
    route (draining owner scope) requested watch ≡ alreadyWatching
  duplicateWatchRefusedForEveryScope owner scope requested = refl , refl

  drainingRefusesAllNewWork : ∀ owner scope requested work →
    route (draining owner scope) requested (execute work) ≡ stopping
  drainingRefusesAllNewWork owner scope requested work = refl

  data Accepted : Endpoint → ℕ → Scope → Work → Set where
    accepted : ∀ {owner scope work} → Accepted (live owner scope) owner scope work

  activeWorkReachesOwner : ∀ owner scope work →
    route (live owner scope) scope (execute work) ≡ forward owner
  activeWorkReachesOwner owner scope work with equal scope scope
  ... | yes _ = refl
  ... | no different = ⊥-elim (different refl)

  receiptMatchesRoute : ∀ {owner endpoint scope work} →
    Accepted endpoint owner scope work → route endpoint scope (execute work) ≡ forward owner
  receiptMatchesRoute (accepted {owner} {scope} {work}) =
    activeWorkReachesOwner owner scope work

  ownerIsUnique : ∀ {endpoint first second scope otherScope a b} →
    Accepted endpoint first scope a → Accepted endpoint second otherScope b →
    first ≡ second × scope ≡ otherScope
  ownerIsUnique accepted accepted = refl , refl

  wrongScopeCannotExecute : ∀ {owner scope requested work} →
    scope ≢ requested → Accepted (live owner scope) owner requested work → ⊥
  wrongScopeCannotExecute different accepted = different refl

  -- The receiver checks the incarnation carried by the request.
  oldOwnerCannotAccept : ∀ {owner scope work old} →
    old ≢ owner → Accepted (live owner scope) old scope work → ⊥
  oldOwnerCannotAccept different accepted = different refl

```

The host takes the slot count from the judge settings. Giving the host a
second independent limit would let it admit more reviews than requested.
Every admitted ticket names a slot below the configured count, including
when an old attempt is still waiting for cleanup. With one worker the
only possible slot is zero. Control messages remain outside the pool.

```agda
  module Control (settings : Config.Judge) where
    capacity = Config.capacity (Config.Judge.workers settings)
    module Pool = Coordinator.Pool capacity

    slotWithinLimit : ∀ (slot : Pool.Slot) → Fin.toℕ slot Nat.< capacity
    slotWithinLimit = Data.Fin.Properties.toℕ<n
    open Pool

    WorkerPoolDrained : State → Set
    WorkerPoolDrained s = ∀ slot → Σ ℕ (λ next → State.cells s slot ≡ Coordinator.free next)

    record Registry : Set where
      field
        pool : ℕ → Maybe State
        selections : List (Scope × O.Pin)
        outstandingReplies : ℕ → List ℕ
        exitedOwners : List ℕ
        operations : Observations

    module Bound (registry : Registry) where
      open Transitions (Registry.operations registry)

      OwnsPool : ℕ → State → Set
      OwnsPool owner s = Registry.pool registry owner ≡ just s

      PinInScope : Scope → O.Pin → Set
      PinInScope scope selected = (scope , selected) ∈ Registry.selections registry

      -- The trusted database observation reaches the owner independently of
      -- whether it can dispatch another worker.
      observeSource : ∀ s row → O.SnapshotValid row →
        Advances (O.Snapshot.revision row) (State.source s (Selection.identity row)) →
        Step s (observed row)
          (setSource s (Selection.identity row) (O.Snapshot.revision row))
      observeSource = observeRegardlessOfCapacity

      repairReleasesOnlySelected : ∀ {endpoint owner scope work s p} →
        Accepted endpoint owner scope work → OwnsPool owner s → PinInScope scope p →
        RepairFor work p → p ∈ Observations.validatedRepairs (Registry.operations registry) →
        Current s p → Step s (retryRequested p) (record s { cycle = Watch.release p (State.cycle s) })
      repairReleasesOnlySelected _ _ _ _ validated current = retryOne validated current

      data Dispatched : Endpoint → ℕ → State → Ticket → State → Set where
        dispatchAtOwner : ∀ {owner scope s t} →
          OwnsPool owner s → PinInScope scope (Ticket.pin t) → Admission s t →
          Dispatched (live owner scope) owner s t (put s t (Coordinator.evaluating 0))

      dispatchIsPoolStep : ∀ {endpoint owner s t next} →
        Dispatched endpoint owner s t next → Step s (dispatch t) next
      dispatchIsPoolStep (dispatchAtOwner _ _ admission) = begin admission

      data RetireForRepair : Endpoint → ℕ → Scope → Work → State → Ticket → State → Set where
        retireCurrent : ∀ {endpoint owner scope work s t phase} →
          Accepted endpoint owner scope work → OwnsPool owner s →
          PinInScope scope (Ticket.pin t) → RepairFor work (Ticket.pin t) →
          Current s (Ticket.pin t) → Owns s t phase →
          RetireForRepair endpoint owner scope work s t (retiring s t)

      repairRetiresOwnedAttempt : ∀ {endpoint owner scope work s t next} →
        RetireForRepair endpoint owner scope work s t next → Step s (retire t) next
      repairRetiresOwnedAttempt (retireCurrent _ _ _ _ _ ownership) = stop ownership

      repairMatchesPin : ∀ {endpoint owner scope work s t next} →
        RetireForRepair endpoint owner scope work s t next → RepairFor work (Ticket.pin t)
      repairMatchesPin (retireCurrent _ _ _ repair _ _) = repair

      retiredAttemptKeepsSlot : ∀ {endpoint owner scope work s t next} →
        RetireForRepair endpoint owner scope work s t next → Owns next t Coordinator.draining
      retiredAttemptKeepsSlot {s = s} {t} (retireCurrent _ _ _ _ _ _) =
        Coordinator.replaceSame _≟_ (State.cells s) (Ticket.slot t)
          (Coordinator.occupied (Ticket.generation t) (Ticket.pin t) Coordinator.draining)

      -- Forwarding is possible only through the live owner. While draining,
      -- the host handles readback and cleanup for requests already forwarded.
      data Forwarded : Endpoint → ℕ → Scope → State → Ticket → ℕ → State → Set where
        issue : ∀ {owner scope s t request next} →
          OwnsPool owner s → PinInScope scope (Ticket.pin t) → Step s (submit t request) next →
          Forwarded (live owner scope) owner scope s t request next

      cannotForwardWhileDraining : ∀ {owner scope s t request next} →
        Forwarded (draining owner scope) owner scope s t request next → ⊥
      cannotForwardWhileDraining ()

      forwardingRequiresOwnership : ∀ {endpoint owner scope s t request next} →
        Forwarded endpoint owner scope s t request next →
        OwnsPool owner s × (PinInScope scope (Ticket.pin t) × Current s (Ticket.pin t))
      forwardingRequiresOwnership (issue ownership inScope step) =
        ownership , inScope , submissionRequiresCurrent step

```

A stopped listener is a poor witness for a clean shutdown. One worker may still be
publishing and a reply may still be in transit. `DrainReceipt` requires both an
inactive pool belonging to this owner and settlement of replies. These facts are
parameters supplied by the service. Even with both, the replacement host uses
`settle` to learn the outcome of a database write.

```agda
    record DrainReceipt (registry : Registry) (owner : ℕ) : Set where
      field
        workers : State
        ownership : Registry.pool registry owner ≡ just workers
        inactive : WorkerPoolDrained workers
        repliesSettled : Registry.outstandingReplies registry owner ≡ []

    module OwnedLifecycle (registry : Registry) where
      data Change : Endpoint → LifecycleEvent → Endpoint → Set where
        claim : ∀ {next scope} → Change (vacant next) (invoked watch) (live next scope)
        closeAdmission : ∀ {owner scope} → Change (live owner scope) beginShutdown (draining owner scope)
        finish : ∀ {owner scope} → DrainReceipt registry owner →
          Change (draining owner scope) drained (vacant (suc owner))
        lostLive : ∀ {owner scope} → (owner ∈ Registry.exitedOwners registry) →
          Change (live owner scope) exited (vacant (suc owner))
        lostDraining : ∀ {owner scope} → (owner ∈ Registry.exitedOwners registry) →
          Change (draining owner scope) exited (vacant (suc owner))

      clientCannotChangeOwner : ∀ {endpoint work next} →
        Change endpoint (invoked (execute work)) next → ⊥
      clientCannotChangeOwner ()

      cannotStartSecondOwner : ∀ {owner scope next} →
        Change (live owner scope) (invoked watch) next → ⊥
      cannotStartSecondOwner ()

      liveReleaseRequiresOwnerLoss : ∀ {owner scope event next} →
        Change (live owner scope) event (vacant next) → (owner ∈ Registry.exitedOwners registry)
      liveReleaseRequiresOwnerLoss (lostLive gone) = gone

      replacementIncreasesIncarnation : ∀ {owner scope event next} →
        Change (draining owner scope) event (vacant next) → next ≡ suc owner
      replacementIncreasesIncarnation (finish _) = refl
      replacementIncreasesIncarnation (lostDraining _) = refl

```
