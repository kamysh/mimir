# What can an interrupted operation leave behind?

Identify the last effect that could have changed durable state. A failed reply
after a write calls for readback. An earlier admission failure can return its
correction directly.

After a write loses its reply, a fresh read can reveal that the
change already landed.

Replaying immediately saves the read but risks applying the same
change again.

Suppose an operation makes two successful private reads and then stops. Keeping a
checkpoint after every read would require a rule for when each checkpoint becomes
stale. The contract instead asks what a fresh attempt can observe. `Interrupted`
describes stopping at a prefix. `Failed` accounts for an observed failure.
`Attempts*` permits a sequence of both before a completion.

```agda
{-# OPTIONS --safe #-}
-- Recovery is stated over the world affected by the existing effect protocol.
module Mimir.Recovery
  (World Effect Result : Set)
  (ObservationIndex : World → Set)
  (Reply : Effect → Set)
  (Atomic : World → (effect : Effect) → Reply effect → World → Set)
  (Crash : World → World → Set)
  (Observation : (initial : World) → ObservationIndex initial → Set)
  (observe : (initial : World) → (index : ObservationIndex initial) → World → Observation initial index)
  (finish : Result → World → World)
  (Succeeded : Result → Set)
  (Integrity : World → Set) where

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym; subst₂)
import Mimir.Effects as Effects

module E = Effects.Protocol Effect Reply
open E using (Script; done; ask; Event; Prefix)

-- An interruption occurs while an operation still has an effect to perform.
-- Once it has returned, its result has been received and it is complete.
data Interrupted : Script Result → World → World → Set where
  stopped : ∀ {effect next before after} → Crash before after → Interrupted (ask effect next) before after
  replied : ∀ {effect next reply before middle after} →
    Atomic before effect reply middle → Interrupted (next reply) middle after →
    Interrupted (ask effect next) before after

-- These are the operation's existing unsuccessful results, not new errors.
-- Returning an error does not publish a successful result into the world.
-- Any durable change before that return is still accounted for by Atomic.
data Failed : Script Result → World → World → Set where
  failedReturn : ∀ {result world} → ¬ Succeeded result →
    Failed (done result) world world
  failedReply : ∀ {effect next reply before middle after} →
    Atomic before effect reply middle → Failed (next reply) middle after →
    Failed (ask effect next) before after

data Attempts* (program : Script Result) : World → World → Set where
  noAttempts : ∀ {world} → Attempts* program world world
  afterInterruption : ∀ {before middle after} →
    Interrupted program before middle → Attempts* program middle after → Attempts* program before after
  afterFailure : ∀ {before middle after} →
    Failed program before middle → Attempts* program middle after → Attempts* program before after

data Completed : Script Result → World → World → Set where
  returned : ∀ {result world} → Succeeded result → Completed (done result) world (finish result world)
  replied : ∀ {effect next reply before middle after} →
    Atomic before effect reply middle → Completed (next reply) middle after →
    Completed (ask effect next) before after

data Applied : List Event → World → World → Set where
  noEffects : ∀ {world} → Applied [] world world
  appliedEffect : ∀ {effect reply events before middle after} →
    Atomic before effect reply middle → Applied events middle after →
    Applied ((effect , reply) ∷ events) before after

completedTrace : ∀ {program before after} → Completed program before after →
  Σ (List Event) (λ events → Σ Result (λ result → Σ World (λ middle →
    E.Runs program events result × Succeeded result × Applied events before middle × after ≡ finish result middle)))
completedTrace (returned {result = result} {world = world} success) =
  [] , result , world , E.returned result , success , noEffects , refl
completedTrace (replied {effect = effect} {next = next} {reply = reply} atomic rest)
  with completedTrace rest
... | events , result , middle , execution , success , effects , finalized =
  ((effect , reply) ∷ events) , result , middle , E.replied effect next reply execution ,
  success , appliedEffect atomic effects , finalized

-- Transition systems allow the existing unbounded read protocols to use the
-- same recovery gate as finite scripts. No traversal fuel is introduced.
```

A script can describe a fixed finite computation. A service may repeatedly wait for
replies before it can finish. `Next` exposes one decision at a time and
`MachineRuns` gives meaning to finite evidence about that machine. This permits
reasoning about a stopped execution without assuming a future reply.

The application chooses a state type and a transition before asking for
a proof. For example, a search can have pending neighbors while a final
write awaits only a receipt. Hiding the state type in a machine record
would let the certificate bring its own transition system. `Machine`
takes the type as a parameter. `Certified` refers to that particular
machine, so a proof for an immediate refusal cannot replace one for
the specified search. `Recoverable` specializes this to finite scripts.

```agda
data Next (State : Set) : Set where
  returned : Result → Next State
  perform : (effect : Effect) → (Reply effect → State) → Next State

record Machine (State : Set) : Set where
  field
    next : State → Next State

module MachineRuns {State : Set} (machine : Machine State) where
  open Machine machine

  data StoppedRun : State → World → World → Set where
    interrupted : ∀ {state effect continuation before after} →
      next state ≡ Next.perform effect continuation → Crash before after → StoppedRun state before after
    replied : ∀ {state effect continuation reply before middle after} →
      next state ≡ Next.perform effect continuation → Atomic before effect reply middle →
      StoppedRun (continuation reply) middle after → StoppedRun state before after

  data FailedRun : State → World → World → Set where
    failed : ∀ {state result world} → next state ≡ Next.returned result → ¬ Succeeded result → FailedRun state world world
    replied : ∀ {state effect continuation reply before middle after} →
      next state ≡ Next.perform effect continuation → Atomic before effect reply middle →
      FailedRun (continuation reply) middle after → FailedRun state before after

  data CompletedRun : State → World → World → Set where
    returned : ∀ {state result world} → next state ≡ Next.returned result → Succeeded result →
      CompletedRun state world (finish result world)
    replied : ∀ {state effect continuation reply before middle after} →
      next state ≡ Next.perform effect continuation → Atomic before effect reply middle →
      CompletedRun (continuation reply) middle after → CompletedRun state before after

  data AttemptedRuns (initial : State) : World → World → Set where
    none : ∀ {world} → AttemptedRuns initial world world
    interrupted : ∀ {before middle after} → StoppedRun initial before middle →
      AttemptedRuns initial middle after → AttemptedRuns initial before after
    failed : ∀ {before middle after} → FailedRun initial before middle →
      AttemptedRuns initial middle after → AttemptedRuns initial before after

  data MachinePrefix : State → List Event → State → Set where
    stopped : ∀ state → MachinePrefix state [] state
    replied : ∀ {state effect continuation reply events final} → next state ≡ Next.perform effect continuation →
      MachinePrefix (continuation reply) events final → MachinePrefix state ((effect , reply) ∷ events) final

  appendPrefix : ∀ {start middle final first second} → MachinePrefix start first middle →
    MachinePrefix middle second final → MachinePrefix start (first ++ second) final
  appendPrefix (stopped state) second = second
  appendPrefix (replied step rest) second = replied step (appendPrefix rest second)

scriptStep : Script Result → Next (Script Result)
scriptStep (done result) = Next.returned result
scriptStep (ask effect continuation) = Next.perform effect continuation

scriptMachine : Machine (Script Result)
scriptMachine = record { next = scriptStep }

module Finite = MachineRuns scriptMachine

finiteInterruption : ∀ {program before after} → Finite.StoppedRun program before after → Interrupted program before after
finiteInterruption {done result} (Finite.interrupted () crash)
finiteInterruption {ask effect continuation} (Finite.interrupted refl crash) = stopped crash
finiteInterruption {done result} (Finite.replied () atomic rest)
finiteInterruption {ask effect continuation} (Finite.replied refl atomic rest) = replied atomic (finiteInterruption rest)

finiteFailure : ∀ {program before after} → Finite.FailedRun program before after → Failed program before after
finiteFailure {done result} (Finite.failed refl notSuccessful) = failedReturn notSuccessful
finiteFailure {ask effect continuation} (Finite.failed () notSuccessful)
finiteFailure {done result} (Finite.replied () atomic rest)
finiteFailure {ask effect continuation} (Finite.replied refl atomic rest) = failedReply atomic (finiteFailure rest)

finiteCompletion : ∀ {program before after} → Finite.CompletedRun program before after → Completed program before after
finiteCompletion {done result} (Finite.returned refl succeeded) = returned succeeded
finiteCompletion {ask effect continuation} (Finite.returned () succeeded)
finiteCompletion {done result} (Finite.replied () atomic rest)
finiteCompletion {ask effect continuation} (Finite.replied refl atomic rest) = replied atomic (finiteCompletion rest)

finiteAttempts : ∀ {program before after} → Finite.AttemptedRuns program before after → Attempts* program before after
finiteAttempts Finite.none = noAttempts
finiteAttempts (Finite.interrupted first rest) = afterInterruption (finiteInterruption first) (finiteAttempts rest)
finiteAttempts (Finite.failed first rest) = afterFailure (finiteFailure first) (finiteAttempts rest)

record ScriptRecovery (Input : Set) : Set where
  field
    -- A pure expected observation also describes generative operations: the
    -- business result is specified without choosing PostgreSQL's future UUID.
    expected : (input : Input) → (initial : World) → (index : ObservationIndex initial) → Observation initial index
    script : Input → Script Result
  Goal : Input → World → World → Set
  Goal input before after = ∀ index → observe before index after ≡ expected input before index
  field
    converges : ∀ input before interrupted final →
      Attempts* (script input) before interrupted →
      (completed : Completed (script input) interrupted final) →
      ∀ index → observe before index final ≡
        expected input before index
    rollbackInterrupted : ∀ input before after → Interrupted (script input) before after → after ≡ before
    rollbackFailed : ∀ input before after → Failed (script input) before after → after ≡ before

```

The expected observation is indexed by the original world. Look at the arguments of
`converges`. The caller has to exhibit a completed run after the attempts.
Termination is not a consequence. The rollback fields say that failed and
interrupted attempts in this model preserve the business world. `restartsFresh`
chains those equalities. A lost acknowledgement after a possible commit cannot
simply be classified as such a rollback.

```agda
record Certified {State : Set} (machine : Machine State) (Input : Set) : Set where
  field
    initial : Input → State
    expected : (input : Input) → (before : World) → (index : ObservationIndex before) → Observation before index
  module Runs = MachineRuns machine
  Goal : Input → World → World → Set
  Goal input before after = ∀ index → observe before index after ≡ expected input before index
  field
    converges : ∀ input before middle after → Runs.AttemptedRuns (initial input) before middle →
      Runs.CompletedRun (initial input) middle after → Goal input before after
    rollbackInterrupted : ∀ input before after → Runs.StoppedRun (initial input) before after → after ≡ before
    rollbackFailed : ∀ input before after → Runs.FailedRun (initial input) before after → after ≡ before

  -- Every unsuccessful attempt restores the original business state.
  -- A new attempt therefore starts afresh; it consumes no saved progress.
  restartsFresh : ∀ input before after → Runs.AttemptedRuns (initial input) before after → after ≡ before
  restartsFresh input before .before Runs.none = refl
  restartsFresh input before after (Runs.interrupted {middle = middle} first rest) =
    trans (restartsFresh input middle after rest) (rollbackInterrupted input before middle first)
  restartsFresh input before after (Runs.failed {middle = middle} first rest) =
    trans (restartsFresh input middle after rest) (rollbackFailed input before middle first)

Recoverable : Set → Set
Recoverable = Certified scriptMachine

```

## What a recovery certificate alone cannot establish

An operation that always refuses to write could restore the old state
perfectly. To rule it out, fix the required first state and the decision
at every state **outside** the certificate. A decision either specifies
the exact answer or names the next effect and explains how each reply
changes the remaining work. For example, a failed database read and a
successful read of an empty list can lead to different answers. Keeping
the replies in `Path` makes the distinction observable.

`FinitePlan` is an induction tree over all permitted replies. A service
must answer each outstanding effect for progress to apply. It may answer
differently on repeated calls, so `Answers` sees the history, newest
first. The number indexes an environmental bound on growth during graph
reads. Ordinary scripts place no restriction on answers. A timeout or
crash before a reply belongs to the interruption law instead.

```agda
Allowance = ℕ → (e : Effect) → Reply e → ℕ → Set

data Path {S : Set} (rule : S → Next S) : S → List Event → Result → Set where
  pathEnd : ∀ {s r} → rule s ≡ Next.returned r → Path rule s [] r
  issue : ∀ {s e k x es r} → rule s ≡ Next.perform e k →
    Path rule (k x) es r → Path rule s ((e , x) ∷ es) r

data FinitePlan {S : Set} (rule : S → Next S) (allow : Allowance) : ℕ → S → Set where
  leaf : ∀ {n s r} → rule s ≡ Next.returned r → FinitePlan rule allow n s
  branch : ∀ {n s e k} → rule s ≡ Next.perform e k →
    (∀ x m → allow n e x m → FinitePlan rule allow m (k x)) →
    FinitePlan rule allow n s

Answers : Allowance → Set
Answers allow = List Event → (n : ℕ) → (e : Effect) →
  Σ (Reply e) (λ x → Σ ℕ (allow n e x))

module Evaluate {S : Set} {rule : S → Next S} {allow : Allowance}
  (supply : Answers allow) where
  outcome : ∀ {n s} → FinitePlan rule allow n s → List Event → List Event × Result
  outcome (leaf {r = r} _) history = [] , r
  outcome {n} (branch {e = e} _ more) history with supply history n e
  ... | x , m , ok with outcome (more x m ok) ((e , x) ∷ history)
  ...   | es , r = ((e , x) ∷ es) , r

  realizes : ∀ {n s} (p : FinitePlan rule allow n s) h →
    let es , r = outcome p h in Path rule s es r
  realizes (leaf eq) h = pathEnd eq
  realizes {n} (branch {e = e} eq more) h with supply h n e
  ... | x , m , ok = issue eq (realizes (more x m ok) ((e , x) ∷ h))
```

## Coverage without assuming a successful leaf

For a lookup that reports a missing record, the empty response is a
required outcome too. A premise that already asserts success at the
last step cannot detect a missing rejection. Instead `Coverage` splits
at every decision, including intermediate ones. A return names the
exact result. A request names the effect, gives the next state for
every allowed answer and accounts for interruption before the answer.
An outstanding request is a wait, never proof that the provider will
respond. Induction on the plan excludes an endless chain of answered
steps. No global oracle needs to answer unreachable requests.

`completeness` constructs this tree with the reference and registered
machines side by side. For a concrete history, `totalAnswer` gives an
answer and excludes any other result for the same observations.
`rejectTrace` and `failureJustification` go both ways between a terminal
refusal and its precise applied history. An error string on its own
cannot justify a failure. The operation's decoder or transition fixes
the error. `retryOutcome` includes rejection on retry as well as success.
For example, a successful reconnect can still find a stale revision.
These laws cover the specified transition system. The choice of rule,
the adequacy of its domain and the availability of an external service
require separate evidence.

```agda
data Coverage {S : Set} (reference actual : S → Next S) (allow : Allowance) :
    ℕ → S → S → Set where
  coveredReturn : ∀ {s t r n} → reference s ≡ Next.returned r → actual t ≡ Next.returned r →
    Coverage reference actual allow n s t
  waiting : ∀ {s t e k h n} → reference s ≡ Next.perform e k → actual t ≡ Next.perform e h →
    (∀ x m → allow n e x m → Coverage reference actual allow m (k x) (h x)) →
    Coverage reference actual allow n s t

cover : ∀ {S : Set} {rule : S → Next S} {allow n s} → FinitePlan rule allow n s →
  Coverage rule rule allow n s s
cover (leaf eq) = coveredReturn eq eq
cover (branch eq more) = waiting eq eq (λ x m ok → cover (more x m ok))

uniqueAnswer : ∀ {S} {rule : S → Next S} {s es a b} →
  Path rule s es a → Path rule s es b → a ≡ b
uniqueAnswer (pathEnd eq) (pathEnd eq′) with trans (sym eq) eq′
... | refl = refl
uniqueAnswer (issue eq rest) (issue eq′ rest′) with trans (sym eq) eq′
... | refl = uniqueAnswer rest rest′

record Laws {S I : Set} {machine : Machine S} (op : Certified machine I) (i : I)
  (first : S) (rule : S → Next S) (allow : Allowance) : Set where
  open Certified op
  open Machine machine
  field
    entry : initial i ≡ first
    transition : next ≡ rule
    finite : ∀ n → FinitePlan rule allow n first

  correctness : ∀ {es r} → Path next (initial i) es r → Path rule first es r
  correctness {es} {r} = subst₂
    (λ f s → Path f s es r) transition entry

  implement : ∀ {es r} → Path rule first es r → Path next (initial i) es r
  implement {es} {r} = subst₂
    (λ f s → Path f s es r) (sym transition)
    (sym entry)

  progress : ∀ n supply → let es , r = Evaluate.outcome supply (finite n) []
    in Path next (initial i) es r
  progress n supply = implement (Evaluate.realizes supply (finite n) [])

  completeness : ∀ n → Coverage rule next allow n first (initial i)
  completeness n = subst₂ (λ f t → Coverage rule f allow n first t)
    (sym transition) (sym entry) (cover (finite n))

  totalAnswer : ∀ n supply →
    let es , r = Evaluate.outcome supply (finite n) []
    in Path next (initial i) es r × (∀ other → Path next (initial i) es other → other ≡ r)
  totalAnswer n supply = progress n supply , λ other path → uniqueAnswer path (progress n supply)

  rejectTrace : ∀ {s es r w u} → Path next s es r → Applied es w u →
    ¬ Succeeded r → Runs.FailedRun s w u
  rejectTrace (pathEnd eq) noEffects bad = Runs.failed eq bad
  rejectTrace (issue eq rest) (appliedEffect atomic effects) bad =
    Runs.replied eq atomic (rejectTrace rest effects bad)

  explain : ∀ {s w w′} → Runs.FailedRun s w w′ →
    Σ (List Event) (λ es → Σ Result (λ r → Path next s es r × Applied es w w′ × ¬ Succeeded r))
  explain (Runs.failed eq bad) = [] , _ , pathEnd eq , noEffects , bad
  explain (Runs.replied eq atomic rest) with explain rest
  ... | es , r , path , applied , bad = _ , r , issue eq path , appliedEffect atomic applied , bad

  failureJustification : ∀ {w w′} → Runs.FailedRun (initial i) w w′ →
    Σ (List Event) (λ es → Σ Result (λ r → Path rule first es r × Applied es w w′ × ¬ Succeeded r))
  failureJustification failedRun with explain failedRun
  ... | es , r , path , applied , bad = es , r , correctness path , applied , bad

  -- The same observation sequence cannot justify a refusal and
  -- authorize an answer. No comparison of higher-order states is needed.
  excludesFailure : ∀ {es r b} → Path rule first es r → Succeeded r →
    Path next (initial i) es b → ¬ Succeeded b → ⊥
  excludesFailure required ok actual bad with uniqueAnswer required (correctness actual)
  ... | refl = bad ok

  -- An externally possible sequence of replies witnesses an actual
  -- successful run. Applied constrains effects, never the machine's result.
  execute : ∀ {s es r w u} → Path next s es r → Applied es w u →
    Succeeded r → Runs.CompletedRun s w (finish r u)
  execute (pathEnd eq) noEffects ok = Runs.returned eq ok
  execute (issue eq rest) (appliedEffect atomic effects) ok =
    Runs.replied eq atomic (execute rest effects ok)

  recovery : ∀ w u → Runs.AttemptedRuns (initial i) w u →
    (u ≡ w) × (∀ v → Runs.CompletedRun (initial i) u v → Goal i w v)
  recovery w u attempts = restartsFresh i w u attempts , λ v → converges i w u v attempts

  retryOutcome : ∀ w u v → Runs.AttemptedRuns (initial i) w u →
    ∀ n supply → let es , r = Evaluate.outcome supply (finite n) []
    in Applied es u v →
      (Succeeded r → Runs.CompletedRun (initial i) u (finish r v) × Goal i w (finish r v)) ×
      (¬ Succeeded r → Runs.FailedRun (initial i) u v × v ≡ w)
  retryOutcome w u v attempts n supply applied =
    (λ ok → let completed = execute (progress n supply) applied ok
            in completed , converges i w u _ attempts completed) ,
    (λ bad → let refused = rejectTrace (progress n supply) applied bad
             in refused , trans (rollbackFailed i u v refused) (restartsFresh i w u attempts))

  -- A committed effect with a lost reply is outside AttemptedRuns.
  -- Preserve the actual observation until the caller has read it back.
  committedObservation : ∀ w v → Runs.CompletedRun (initial i) w v →
    ∀ index → observe w index v ≡ expected i w index
  committedObservation w v completed = converges i w w v Runs.none completed

unrestricted : Allowance
unrestricted n e x m = n ≡ m

scriptFinite : ∀ n p → FinitePlan scriptStep unrestricted n p
scriptFinite n (done r) = leaf refl
scriptFinite n (ask e k) = branch refl (λ x m _ → scriptFinite m (k x))

scriptLaws : ∀ {I} (op : Recoverable I) i p → Certified.initial op i ≡ p →
  Laws op i p scriptStep unrestricted
scriptLaws op i p eq = record { entry = eq ; transition = refl ; finite = λ n → scriptFinite n p }

fromScript : ∀ {Input} → ScriptRecovery Input → Recoverable Input
fromScript certified = record
  { initial = ScriptRecovery.script certified
  ; expected = ScriptRecovery.expected certified
  ; converges = λ input before middle after attempts completed →
      ScriptRecovery.converges certified input before middle after (finiteAttempts attempts) (finiteCompletion completed)
  ; rollbackInterrupted = λ input before after attempt →
      ScriptRecovery.rollbackInterrupted certified input before after (finiteInterruption attempt)
  ; rollbackFailed = λ input before after attempt →
      ScriptRecovery.rollbackFailed certified input before after (finiteFailure attempt)
  }

module ReadOnlyMachine {State : Set} (machine : Machine State)
  (unchangedEffect : ∀ before effect reply after → Atomic before effect reply after → after ≡ before)
  (unchangedCrash : ∀ before after → Crash before after → after ≡ before)
  (unchangedFinish : ∀ result world → finish result world ≡ world) where
  module M = MachineRuns machine
  RecoverableFor : Set → Set
  RecoverableFor = Certified machine

  interruptedUnchanged : ∀ {state before after} → M.StoppedRun state before after → after ≡ before
  interruptedUnchanged (M.interrupted ready crash) = unchangedCrash _ _ crash
  interruptedUnchanged (M.replied ready atomic rest) =
    trans (interruptedUnchanged rest) (unchangedEffect _ _ _ _ atomic)

  failedUnchanged : ∀ {state before after} → M.FailedRun state before after → after ≡ before
  failedUnchanged (M.failed ready notSuccessful) = refl
  failedUnchanged (M.replied ready atomic rest) =
    trans (failedUnchanged rest) (unchangedEffect _ _ _ _ atomic)

  completedUnchanged : ∀ {state before after} → M.CompletedRun state before after → after ≡ before
  completedUnchanged (M.returned {result = result} {world = world} ready succeeded) = unchangedFinish result world
  completedUnchanged (M.replied ready atomic rest) =
    trans (completedUnchanged rest) (unchangedEffect _ _ _ _ atomic)

  attemptsUnchanged : ∀ {state before after} → M.AttemptedRuns state before after → after ≡ before
  attemptsUnchanged M.none = refl
  attemptsUnchanged (M.interrupted first rest) = trans (attemptsUnchanged rest) (interruptedUnchanged first)
  attemptsUnchanged (M.failed first rest) = trans (attemptsUnchanged rest) (failedUnchanged first)

  readOnly : ∀ {Input} → (Input → State) → RecoverableFor Input
  readOnly initial = record
    { initial = initial
    ; expected = λ _ world index → observe world index world
    ; converges = λ input before middle after attempts completed index →
        cong (observe before index) (trans (completedUnchanged completed) (attemptsUnchanged attempts))
    ; rollbackInterrupted = λ _ _ _ → interruptedUnchanged
    ; rollbackFailed = λ _ _ _ → failedUnchanged
    }

-- A pure result has no effects before its response is returned.
module Pure {Input : Set} (answer : Input → Result) where

  unchanged : ∀ input → Succeeded (answer input) → ∀ before after →
    Attempts* (done (answer input)) before after → after ≡ before
  unchanged input success before .before noAttempts = refl
  unchanged input success before after (afterInterruption () rest)
  unchanged input success before after (afterFailure (failedReturn failed) rest) = ⊥-elim (failed success)

  convergesPure : ∀ input before middle final →
    Attempts* (done (answer input)) before middle → Completed (done (answer input)) middle final →
    ∀ index → observe before index final ≡ observe before index (finish (answer input) before)
  convergesPure input before middle .(finish (answer input) middle) attempts (returned success) index =
    cong (λ world → observe before index (finish (answer input) world)) (unchanged input success before middle attempts)

  pure : Recoverable Input
  pure = fromScript record
    { expected = λ input world index → observe world index (finish (answer input) world)
    ; script = λ input → done (answer input)
    ; converges = convergesPure
    ; rollbackInterrupted = λ _ _ _ ()
    ; rollbackFailed = λ _ _ _ → λ { (failedReturn _) → refl }
    }
    where
    pureAttempts : ∀ input before after → Attempts* (done (answer input)) before after → after ≡ before
    pureAttempts input before .before noAttempts = refl
    pureAttempts input before after (afterInterruption () rest)
    pureAttempts input before after (afterFailure (failedReturn failed) rest) = pureAttempts input before after rest

-- A read-only family needs no per-query recovery machinery. Its existing
-- result specification remains authoritative; this proof concerns recovery.
module ReadOnly
  (unchangedEffect : ∀ before effect reply after → Atomic before effect reply after → after ≡ before)
  (unchangedCrash : ∀ before after → Crash before after → after ≡ before)
  (unchangedFinish : ∀ result world → finish result world ≡ world) where

  interruptedUnchanged : ∀ {program before after} → Interrupted program before after → after ≡ before
  interruptedUnchanged (stopped crash) = unchangedCrash _ _ crash
  interruptedUnchanged (replied atomic rest) =
    trans (interruptedUnchanged rest) (unchangedEffect _ _ _ _ atomic)

  failedUnchanged : ∀ {program before after} → Failed program before after → after ≡ before
  failedUnchanged (failedReturn failed) = refl
  failedUnchanged (failedReply atomic rest) =
    trans (failedUnchanged rest) (unchangedEffect _ _ _ _ atomic)

  attemptsUnchanged : ∀ {program before after} → Attempts* program before after → after ≡ before
  attemptsUnchanged noAttempts = refl
  attemptsUnchanged (afterInterruption first rest) =
    trans (attemptsUnchanged rest) (interruptedUnchanged first)
  attemptsUnchanged (afterFailure first rest) =
    trans (attemptsUnchanged rest) (failedUnchanged first)

  completedUnchanged : ∀ {program before after} → Completed program before after → after ≡ before
  completedUnchanged (returned {result = result} {world = world} succeeded) = unchangedFinish result world
  completedUnchanged (replied atomic rest) =
    trans (completedUnchanged rest) (unchangedEffect _ _ _ _ atomic)

  readOnly : ∀ {Input} → (Input → Script Result) → Recoverable Input
  readOnly program = fromScript record
    { expected = λ _ world index → observe world index world
    ; script = program
    ; converges = λ input before middle after attempts completed index →
        cong (observe before index) (trans (completedUnchanged completed) (attemptsUnchanged attempts))
    ; rollbackInterrupted = λ _ _ _ → interruptedUnchanged
    ; rollbackFailed = λ _ _ _ → failedUnchanged
    }

-- Under the agreed transaction boundary, a committed result is received and
-- complete. The attempts being retried are therefore precisely those which
-- left no durable change. This constructor also covers preparatory reads and
-- external work before that final transaction.
```

Different shapes of operation justify restart differently. A read leaves no mutation
to undo. A transaction needs evidence for the whole change. A final publication can
allow private preparation only if the last call is the point at which the business
result becomes visible. Compare `Transactional` with `FinalPublication` before
choosing the weaker set of assumptions for a new operation.

```agda
record AllOrNothing (Input : Set) : Set where
  field
    expected : (input : Input) → (initial : World) → (index : ObservationIndex initial) → Observation initial index
    script : Input → Script Result
    interruptedUnchanged : ∀ input before after → Interrupted (script input) before after → after ≡ before
    failedUnchanged : ∀ input before after → Failed (script input) before after → after ≡ before
    achieves : ∀ input before after → Completed (script input) before after →
      ∀ index → observe before index after ≡ expected input before index

module Transactional {Input : Set} (one : AllOrNothing Input) where
  open AllOrNothing one

  attemptsUnchanged : ∀ input before after → Attempts* (script input) before after → after ≡ before
  attemptsUnchanged input before .before noAttempts = refl
  attemptsUnchanged input before after (afterInterruption {middle = middle} first rest) =
    trans (attemptsUnchanged input middle after rest) (interruptedUnchanged input before middle first)
  attemptsUnchanged input before after (afterFailure {middle = middle} first rest) =
    trans (attemptsUnchanged input middle after rest) (failedUnchanged input before middle first)

  convergesTransactional : ∀ input before middle after → Attempts* (script input) before middle →
    Completed (script input) middle after → ∀ index →
    observe before index after ≡ expected input before index
  convergesTransactional input before middle after attempts completed index
    with attemptsUnchanged input before middle attempts
  ... | refl = achieves input before after completed index

  transactional : Recoverable Input
  transactional = fromScript record
    { expected = expected
    ; script = script
    ; converges = convergesTransactional
    ; rollbackInterrupted = interruptedUnchanged
    ; rollbackFailed = failedUnchanged
    }

-- One final publication call. Failure leaves no durable change; success is
-- immediately returned. Its goal may describe a database-assigned identity
-- through the returned record rather than prescribing the identity's value.
record FinalCall (Input : Set) : Set where
  field
    effect : Input → Effect
    answer : (input : Input) → Reply (effect input) → Result
    expected : (input : Input) → (before : World) → (index : ObservationIndex before) → Observation before index
    success : ∀ input before reply after → Atomic before (effect input) reply after →
      Succeeded (answer input reply) → ∀ index →
      observe before index (finish (answer input reply) after) ≡ expected input before index
    failureUnchanged : ∀ input before reply after → Atomic before (effect input) reply after →
      ¬ Succeeded (answer input reply) → after ≡ before
    crashUnchanged : ∀ before after → Crash before after → after ≡ before

module FinalPublication {Input : Set} (call : FinalCall Input) where
  open FinalCall call

  program : Input → Script Result
  program input = ask (effect input) (λ reply → done (answer input reply))

  interruptedUnchanged : ∀ input before after → Interrupted (program input) before after → after ≡ before
  interruptedUnchanged input before after (stopped crash) = crashUnchanged before after crash
  interruptedUnchanged input before after (replied atomic ())

  failedUnchanged : ∀ input before after → Failed (program input) before after → after ≡ before
  failedUnchanged input before after (failedReply {reply = reply} atomic (failedReturn notSuccessful)) =
    failureUnchanged input before reply after atomic notSuccessful

  atomicCall : AllOrNothing Input
  atomicCall = record
    { expected = expected
    ; script = program
    ; interruptedUnchanged = interruptedUnchanged
    ; failedUnchanged = failedUnchanged
    ; achieves = λ input before after → λ
        { (replied {reply = reply} atomic (returned succeeded)) → success input before reply _ atomic succeeded }
    }
  module CheckedCall = Transactional atomicCall
  finalPublication : Recoverable Input
  finalPublication = CheckedCall.transactional

```

The caller cannot choose which observations count as essential. For
example, projecting all outcomes to a single value would make a failed
publication indistinguishable from a successful one. `Goal` compares every
specified observation. Optional failures have their own transitions. In
`OperationalLifecycle` a failed log write must still lead to review with
the exact configuration that entered logging.

A saved program counter would be cheap to store but could point into another
request. The index here fixes the operation and input. `advance` extends a witnessed
prefix with the reply belonging to the requested effect. The dispatcher’s `restart`
is deliberately `begin`. Retaining evidence about a prefix does not authorize
resuming midway through a different request.

```agda
data RunState {Input State : Set} {machine : Machine State} (operation : Certified machine Input) (input : Input) : Set where
  running : ∀ events (remaining : State) →
    MachineRuns.MachinePrefix machine (Certified.initial operation input) events remaining → RunState operation input

start : ∀ {Input State} {machine : Machine State} (operation : Certified machine Input) (input : Input) → RunState operation input
start operation input = running [] (Certified.initial operation input) (MachineRuns.stopped _)

advance : ∀ {Input State} {machine : Machine State} (operation : Certified machine Input) input events effect next
  {state : State} →
  MachineRuns.MachinePrefix machine (Certified.initial operation input) events state →
  Machine.next machine state ≡ Next.perform effect next →
  (reply : Reply effect) → RunState operation input
advance {machine = machine} operation input events effect next prefix ready reply =
  running (events ++ ((effect , reply) ∷ [])) (next reply)
    (MachineRuns.appendPrefix machine prefix
      (MachineRuns.replied ready (MachineRuns.stopped _)))

-- The application supplies a total operation mapping for its closed request
-- type; this state cannot contain an uncertified script.
module Dispatcher (Request : Set) (Input : Request → Set)
  (operation : (request : Request) → Recoverable (Input request)) where
  data State : Set where
    running : (request : Request) → (input : Input request) →
      RunState (operation request) input → State

  begin : (request : Request) → (input : Input request) → State
  begin request input = running request input (start (operation request) input)

  restart : (request : Request) → (input : Input request) → State
  restart = begin
```
