# How the watcher keeps independent work moving

An observation that still needs review can have three different reasons
to wait. Another worker owns it, the person owes a real decision, or this
scan already exhausted its opportunity to obtain a valid response.
[Worker admission](JudgeCoordinator.lagda.md) checks current identity,
capacity and exclusive ownership. A [saved case](JudgeRevisionPolicy.lagda.md)
can outlive the process. A refused model reply must never create such a case.

## Give the rest of the queue a turn

The oldest observation receives two malformed replies. A
batch size of one would let it monopolize every immediate scan. Remember
only the identity and source revision for this cycle. Apply the exclusion
before taking the batch limit. The next observation can now proceed.
A newer revision of the first observation is new work. If nothing else
is eligible, wait for an external event. An internal rescan is not such
an event. An arrival for another observation wakes the scanner but
does not replenish a failed revision's allowance. For example, if B arrives
after A exhausted its correction, read A's revision again and work on B.
Resetting everything on each arrival is cheaper to implement but could
keep sending A to the provider indefinitely. A deliberate retry, a
configuration reload or a restart permits another attempt. On restart reconstruct genuine saved cases and begin a new cycle.

A permanent exclusion is easy to query but would leave
a person responsible for a protocol error. Retrying immediately avoids
temporary state but can starve every other observation. Keeping a transient
set requires the owner to distinguish a rescan from an external wake.
It also requires a revision check. A list of identifiers alone cannot
distinguish an edited source from the one whose turn was exhausted.

A watcher must distinguish a wake that changes the available evidence from another
look at the same failed revision. Making every wake forget prior failure would spend
a new attempt on each unrelated arrival. The cycle records which work to skip and
the conditions under which to reconsider it.

An arbitrary predicate could label every revision exhausted without
recording a single failure. Instead the pool starts with `empty`. Retirement
uses `settle` with the observed obstacle for that ticket. `Skipped` needs
a matching entry in that finite history. The coordinator checks this
at dispatch even if a scan supplies an empty exclusion list. A history
keeps the proof independent of the hash table used to look up revisions.
Stale entries cannot match a corrected revision.

An operator who explicitly repairs A has authority over A alone. `release`
removes just that identity and source revision after validation. It cannot
act as a global reload and silently retry B. Ordinary scans have no such
authority. The separate watcher-wide retry signal resets the session.

```agda
{-# OPTIONS --safe #-}
module Mimir.WatchDecisions where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)
open import Relation.Nullary using (Dec; yes; no)
import Mimir.ReviewObservation as O
open import Mimir.UUIDGroups using (_≟UUID_)
import Data.Integer.Properties as Int
import Mimir.JudgeRevisionPolicy as Policy
import Mimir.PendingSelection as Pending

data Wake : Set where
  rescan newWork configurationChanged operatorRetry restarted : Wake

-- The history contains only rejected experience revisions. The same
-- revision may occur more than once without changing the membership rule.
Cycle : Set
Cycle = List O.Pin

empty : Cycle
empty = []

wake : Wake → Cycle → Cycle
wake rescan old = old
wake newWork old = old
wake _ _ = empty

data Skipped : Cycle → O.Pin → Set where
  priorSkip : ∀ {old selected candidate} → Skipped old candidate →
    Skipped (selected ∷ old) candidate
  exhausted : ∀ {old selected candidate} →
    O.Pin.identity selected ≡ O.Pin.identity candidate →
    O.Pin.sourceRevision selected ≡ O.Pin.sourceRevision candidate →
    Skipped (selected ∷ old) candidate

after : Cycle → O.Pin → Policy.Obstacle → Cycle
after old selected (Policy.invalidReply _) = selected ∷ old
after old _ _ = old

settle : Cycle → O.Pin → Maybe Policy.Obstacle → Cycle
settle old selected nothing = old
settle old selected (just reason) = after old selected reason

release : O.Pin → Cycle → Cycle
release target [] = []
release target (p ∷ ps) with O.Pin.identity target ≟UUID O.Pin.identity p
... | no _ = p ∷ release target ps
... | yes _ with O.Pin.sourceRevision target Int.≟ O.Pin.sourceRevision p
...   | no _ = p ∷ release target ps
...   | yes _ = release target ps

releaseClearsTarget : ∀ target old → Skipped (release target old) target → ⊥
releaseClearsTarget target [] ()
releaseClearsTarget target (p ∷ ps) proof with O.Pin.identity target ≟UUID O.Pin.identity p
... | no different with proof
...   | priorSkip prior = releaseClearsTarget target ps prior
...   | exhausted same _ = different (Relation.Binary.PropositionalEquality.sym same)
releaseClearsTarget target (p ∷ ps) proof | yes _ with O.Pin.sourceRevision target Int.≟ O.Pin.sourceRevision p
... | yes _ = releaseClearsTarget target ps proof
... | no different with proof
...   | priorSkip prior = releaseClearsTarget target ps prior
...   | exhausted _ same = different (Relation.Binary.PropositionalEquality.sym same)

releaseAddsNothing : ∀ target old candidate →
  Skipped (release target old) candidate → Skipped old candidate
releaseAddsNothing target [] candidate ()
releaseAddsNothing target (p ∷ ps) candidate proof with O.Pin.identity target ≟UUID O.Pin.identity p
... | no _ with proof
...   | priorSkip prior = priorSkip (releaseAddsNothing target ps candidate prior)
...   | exhausted same rev = exhausted same rev
releaseAddsNothing target (p ∷ ps) candidate proof | yes _ with O.Pin.sourceRevision target Int.≟ O.Pin.sourceRevision p
... | yes _ = priorSkip (releaseAddsNothing target ps candidate proof)
... | no _ with proof
...   | priorSkip prior = priorSkip (releaseAddsNothing target ps candidate prior)
...   | exhausted same rev = exhausted same rev

releaseKeepsOthers : ∀ target old candidate →
  (O.Pin.identity target ≡ O.Pin.identity candidate ×
   O.Pin.sourceRevision target ≡ O.Pin.sourceRevision candidate → ⊥) →
  Skipped old candidate → Skipped (release target old) candidate
releaseKeepsOthers target (p ∷ ps) candidate different (priorSkip prior)
  with O.Pin.identity target ≟UUID O.Pin.identity p
... | no _ = priorSkip (releaseKeepsOthers target ps candidate different prior)
... | yes _ with O.Pin.sourceRevision target Int.≟ O.Pin.sourceRevision p
...   | no _ = priorSkip (releaseKeepsOthers target ps candidate different prior)
...   | yes _ = releaseKeepsOthers target ps candidate different prior
releaseKeepsOthers target (p ∷ ps) candidate different (exhausted same rev)
  with O.Pin.identity target ≟UUID O.Pin.identity p
... | no _ = exhausted same rev
... | yes idMatch with O.Pin.sourceRevision target Int.≟ O.Pin.sourceRevision p
...   | no _ = exhausted same rev
...   | yes revMatch = ⊥-elim (different (trans idMatch same , trans revMatch rev))

unrelatedRemainsAvailable : ∀ (cycle : Cycle) selected candidate reason →
  O.Pin.identity selected ≢ O.Pin.identity candidate →
  (Skipped cycle candidate → ⊥) → Skipped (after cycle selected (Policy.invalidReply reason)) candidate → ⊥
unrelatedRemainsAvailable _ _ _ _ different available (priorSkip old) = available old
unrelatedRemainsAvailable _ _ _ _ different available (exhausted same _) = different same

correctionRemainsAvailable : ∀ (cycle : Cycle) selected candidate reason →
  O.Pin.sourceRevision selected ≢ O.Pin.sourceRevision candidate →
  (Skipped cycle candidate → ⊥) → Skipped (after cycle selected (Policy.invalidReply reason)) candidate → ⊥
correctionRemainsAvailable _ _ _ _ newer available (priorSkip old) = available old
correctionRemainsAvailable _ _ _ _ newer available (exhausted _ same) = newer same

arrivalKeepsExhaustion : ∀ (cycle : Cycle) pin →
  Skipped cycle pin → Skipped (wake newWork cycle) pin
arrivalKeepsExhaustion cycle selected skipped = skipped

resetClearsOnlyTransient : ∀ event cycle pin →
  event ≢ rescan → event ≢ newWork → Skipped (wake event cycle) pin → ⊥
resetClearsOnlyTransient rescan _ _ external _ _ = external refl
resetClearsOnlyTransient newWork _ _ _ reset _ = reset refl
resetClearsOnlyTransient configurationChanged _ _ _ _ ()
resetClearsOnlyTransient operatorRetry _ _ _ _ ()
resetClearsOnlyTransient restarted _ _ _ _ ()
```

## React to replacement, deletion and restoration

Listen for changes at the closest existing directory. Reestablish the
listener after creation, replacement, removal or an event on that directory.
Then compare the current source with the last observation. A directory
event alone supplies no evidence that a configuration changed. A failure
to observe the file must be reported separately from its absence.

For example, a person saves an edit by replacing the file. Watching the old
file alone can miss the next edit. Reopening the directory subscription
costs another operation. Checking the contents after subscribing also avoids
restarting work when an unrelated file changes. A failed read followed by
a deletion must not be collapsed into two identical missing observations.

After validating a changed source, preserve current work if the effective
settings are unchanged. Retire affected attempts under changed settings.
Changing the database or project requires draining the earlier owner.
Starting the new owner immediately would be quicker but could accept
a receipt for the wrong project. A failed validation cannot start work.

```agda
module Monitor (Bytes Scope Settings : Set)
  (sameBytes : (a b : Bytes) → Dec (a ≡ b))
  (sameScope : (a b : Scope) → Dec (a ≡ b))
  (sameSettings : (a b : Settings) → Dec (a ≡ b)) where

  data Observation : Set where
    absent unreadable : Observation
    present : Bytes → Observation

  data Response : Set where
    listen validate restoreAccess restoreFile : Response

```

A missing file on the first observation and a file that vanished after use tell
different stories. The pairs in `compare` preserve that distinction. Arming the
listener before comparing the observations closes a gap in which a second edit could
otherwise go unnoticed.

```agda
  compare : Observation → Observation → Response
  compare _ unreadable = restoreAccess
  compare absent absent = listen
  compare _ absent = restoreFile
  compare (present old) (present new) with sameBytes old new
  ... | yes _ = listen
  ... | no _ = validate
  compare _ (present _) = validate

  record Armed : Set where
    constructor listening
    field current : Observation

  rearm : Observation → Armed → Response
  rearm earlier next = compare earlier (Armed.current next)

  readFailureIsVisible : ∀ earlier →
    rearm earlier (listening unreadable) ≡ restoreAccess
  readFailureIsVisible _ = refl

  data Action : Set where
    awaitCorrection keep retireAffected drain : Action

```

A changed scope can invalidate the meaning of every in-flight request. Retiring a
subset is enough only when the scope agrees. `changeOfScopeDrains` rules out that
shortcut when it differs.

| Validated replacement | Decision |
| --- | --- |
| Absent | Await correction |
| Same scope and settings | Keep working |
| Same scope with different settings | Retire affected work |
| Different scope | Drain the old scope |

```agda
  apply : Scope → Settings → Maybe (Scope × Settings) → Action
  apply _ _ nothing = awaitCorrection
  apply current settings (just (next , revised)) with sameScope current next
  ... | no _ = drain
  ... | yes _ with sameSettings settings revised
  ...   | yes _ = keep
  ...   | no _ = retireAffected

  changeOfScopeDrains : ∀ current settings next revised → current ≢ next →
    apply current settings (just (next , revised)) ≡ drain
  changeOfScopeDrains current settings next revised different with sameScope current next
  ... | no _ = refl
  ... | yes equal = ⊥-elim (different equal)
```
