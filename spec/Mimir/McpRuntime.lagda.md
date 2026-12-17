# What happens to accepted requests during shutdown?

Stop accepting new requests after input closure and drain accepted work. Dropping
a pending response would leave the caller uncertain about an earlier write.

Input closes after two requests while the first is running. Drain
the accepted work while replies remain possible.

Stopping immediately on input closure can abandon the second
caller.

Input and output can close independently. A client may finish sending requests while
still reading responses. If the server cancelled on input closure, accepted work
could vanish. If it ignored loss of the reply channel, owned work might continue
indefinitely with no reader. `InputState` and `Destination` keep those decisions
independent.

```agda
{-# OPTIONS --safe #-}
-- Input closure drains accepted requests. Cancellation requires an owned
-- cleanup receipt before a cancellation response or transport exit.
import Mimir.StandardLibrary
module Mimir.McpRuntime (library : Mimir.StandardLibrary.Contract) where

open import Data.List using (List; []; _∷_; _++_)
open import Data.Product using (Σ; _,_)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Bits using (Byte)
open import Mimir.Text using (Text)
import Mimir.McpInput as InputDependency
private
  module Input = InputDependency library
import Mimir.McpExchange as Exchange
import Mimir.McpEnvelope as Envelope
import Mimir.StructuredValue as JSON
import Mimir.StandardLibrary as Library
import Mimir.ReadLine as Lines

data Exit : Set where
  eof replyClosed : Exit
  readFailure : Text → Exit
  invalidUTF8 : Text → Exit
  arithmeticPanic : Exit

HeldInput = Σ (List Byte) (λ input → Lines.Scanned.remainder (Lines.scan input) ≡ [])

data InputState : Set where accepting closed : InputState
data Destination : Set where resume : Destination; terminate : Exit → Destination

data State : Set where
  reading : State
  executing : JSON.Value → InputState → List HeldInput → Exchange.Script Exchange.Outcome → State
  stopping : Destination → JSON.Value → InputState → List HeldInput → Exchange.Script Exchange.Outcome → State
  exited : Exit → State

bodyOutcome : ∀ {input} → InputState → Input.BodyOutcome input → State
bodyOutcome inputState (Input.blank proof) with inputState
... | accepting = reading
... | closed = exited eof
bodyOutcome inputState (Input.accepted value) = executing
  (Envelope.Identity.value (Envelope.Request.identityValue (Input.request value)))
  inputState [] (Exchange.exchange (Input.request value))
bodyOutcome inputState (Input.rejected failure) = executing JSON.null inputState []
  (Exchange.parseError (Library.JSONError.message failure))
bodyOutcome inputState (Input.panicked message) = exited arithmeticPanic

readOutcome : ∀ {input} → InputState → Input.Outcome input → State
readOutcome inputState (Input.eof proof) = exited eof
readOutcome inputState (Input.invalidUTF8 framed failure) = exited (invalidUTF8 failure)
readOutcome inputState (Input.line framed text parsedBody) = bodyOutcome inputState parsedBody

withPending : List HeldInput → State → State
withPending pending (executing identity inputState held script) = executing identity inputState (held ++ pending) script
withPending pending state = state

acceptedQueuePreservesTail : ∀ inputState pending {input} value →
  withPending pending (bodyOutcome {input = input} inputState (Input.accepted value)) ≡
    executing (Envelope.Identity.value (Envelope.Request.identityValue (Input.request value)))
      inputState pending (Exchange.exchange (Input.request value))
acceptedQueuePreservesTail inputState pending {input} value = refl

```

Assume a request is executing, two more lines arrive and the input then closes. The
first completion must still account for the queue. `finish` skips exhausted or blank
inputs, transfers the tail to a new execution and exits on a closed empty queue. The
decrease in the pending list explains why skipping blanks makes progress.

```agda
finish : InputState → List HeldInput → Exchange.Outcome → State
finish accepting [] Exchange.nextLine = reading
finish closed [] Exchange.nextLine = exited eof
finish inputState ((input , wholeLine) ∷ pending) Exchange.nextLine with Input.Parser.read input
... | Input.eof proof = finish inputState pending Exchange.nextLine
... | Input.line framed text (Input.blank proof) = finish inputState pending Exchange.nextLine
... | outcome = withPending pending (readOutcome inputState outcome)

data Event : Set where
  read : ∀ input → Lines.Scanned.remainder (Lines.scan input) ≡ [] → Event
  ended lostReply : Event
  readError : Text → Event
  cancel : JSON.Value → Event
  effect : Exchange.Event → Event
  returned : Event
  -- External cleanup boundary, like stopOwned and transaction rollback.
  -- Its receipt confirms children stopped and database scopes released.
  -- No unsuccessful cleanup reply can release the stopping state.
  released : Exchange.Script Exchange.Outcome → ⊤ → Event

```

A cancellation is addressed to one active request. Entering a stopping state retains
its script so the service has to account for the right cleanup. Exiting immediately
would hide an outstanding child or database scope from the next request.

| While executing | Decision | After cleanup if required |
| --- | --- | --- |
| Input ends | Keep working with closed input | Drain accepted lines |
| Different ID cancelled | Keep the current exchange | No cleanup requested |
| Active ID cancelled | Stop with resume destination | Continue with the queue |
| Reply channel lost | Stop with termination destination | Exit with reply closure |
| Read fails | Stop with the read error | Exit with that error |

```agda
data Step : State → Event → State → Set where
  received : ∀ input wholeLine → Step reading (read input wholeLine)
    (readOutcome accepting (Input.Parser.read input))
  failedRead : ∀ message → Step reading (readError message) (exited (readFailure message))
  held : ∀ identity pending script input wholeLine →
    Step (executing identity accepting pending script) (read input wholeLine)
      (executing identity accepting (pending ++ ((input , wholeLine) ∷ [])) script)
  endedObserved : ∀ identity inputState pending script →
    Step (executing identity inputState pending script) ended (executing identity closed pending script)
  cancelActive : ∀ identity inputState pending script →
    Step (executing identity inputState pending script) (cancel identity)
      (stopping resume identity inputState pending script)
  cancelOther : ∀ identity other inputState pending script → ¬ (identity ≡ other) →
    Step (executing identity inputState pending script) (cancel other)
      (executing identity inputState pending script)
  replyLost : ∀ identity inputState pending script →
    Step (executing identity inputState pending script) lostReply
      (stopping (terminate replyClosed) identity inputState pending script)
  failedReadDuring : ∀ identity inputState pending script message →
    Step (executing identity inputState pending script) (readError message)
      (stopping (terminate (readFailure message)) identity inputState pending script)
  stopped : ∀ identity inputState pending script →
    Step (stopping resume identity inputState pending script) (released script tt)
      (finish inputState pending Exchange.nextLine)
  stoppedExit : ∀ reason identity inputState pending script →
    Step (stopping (terminate reason) identity inputState pending script) (released script tt) (exited reason)
  replied : ∀ identity inputState pending operation continuation reply →
    Step (executing identity inputState pending (Exchange.ask operation continuation)) (effect (operation , reply))
      (executing identity inputState pending (continuation reply))
  returned : ∀ identity inputState pending outcome →
    Step (executing identity inputState pending (Exchange.done outcome)) returned (finish inputState pending outcome)

data Trace : State → List Event → State → Set where
  empty : ∀ state → Trace state [] state
  more : ∀ {before event middle events after} → Step before event middle →
    Trace middle events after → Trace before (event ∷ events) after

inputClosureKeepsWork : ∀ identity inputState pending script after →
  Step (executing identity inputState pending script) ended after →
  after ≡ executing identity closed pending script
inputClosureKeepsWork identity inputState pending script after (endedObserved _ _ _ _) = refl

queuedRequestsPreserved : ∀ identity pending script input wholeLine after →
  Step (executing identity accepting pending script) (read input wholeLine) after →
  after ≡ executing identity accepting (pending ++ ((input , wholeLine) ∷ [])) script
queuedRequestsPreserved identity pending script input wholeLine after (held _ _ _ _ _) = refl

```

This theorem restricts the next event out of a stopping state. It cannot promise
that such an event arrives or that an external process was actually killed. Those
are obligations of the component providing the release receipt.
`exitHasNoLaterEffect` then extends terminality to whole traces.

```agda
cleanupCannotBeSkipped : ∀ destination identity inputState pending script event after →
  Step (stopping destination identity inputState pending script) event after → event ≡ released script tt
cleanupCannotBeSkipped .resume identity inputState pending script event after (stopped _ _ _ _) = refl
cleanupCannotBeSkipped .(terminate _) identity inputState pending script event after (stoppedExit _ _ _ _ _) = refl

unrelatedCancellationKeepsWork : ∀ identity other inputState pending script after →
  ¬ (identity ≡ other) → Step (executing identity inputState pending script) (cancel other) after →
  after ≡ executing identity inputState pending script
unrelatedCancellationKeepsWork identity .identity inputState pending script after different (cancelActive _ _ _ _) with different refl
... | ()
unrelatedCancellationKeepsWork identity other inputState pending script after different (cancelOther _ _ _ _ _ _) = refl

exitHasNoStep : ∀ reason event after → Step (exited reason) event after → ⊥
exitHasNoStep reason event after ()

exitHasNoLaterEffect : ∀ reason events after → Trace (exited reason) events after → events ≡ []
exitHasNoLaterEffect reason .[] .(exited reason) (empty _) = refl
exitHasNoLaterEffect reason .(_ ∷ _) after (more () tail)
```
