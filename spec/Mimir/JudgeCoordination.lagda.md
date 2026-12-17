# Scheduling independent judge reviews

One coordinator owns the scheduling state. For each experience UUID it
tracks the newest source revision it has observed. A worker receives a pinned
review and returns messages addressed to its attempt. It has no access to
mutable coordinator state. The coordinator handles one message at a time
and never awaits a worker, its subprocess, or a publication inside that
message handler. This contract replaces the serial review-dispatch path in
[JudgeWorkflow](JudgeWorkflow.lagda.md). The existing judge protocol still
governs individual review conversations, tool admission, and recovery.

## Pending work and attempts

An experience revision is pending when its PostgreSQL reviewed revision
lags its source revision. A hold from the existing repair policy can make
pending work ineligible. An attempt is temporary work on a particular
source and review pin. Observing an attempt, dropping an attempt, or
receiving a model response never changes whether the source is pending.

PostgreSQL retains the backlog. Only fetch bounded pages of eligible
candidates, and do not consume a backend slot for work that has yet to be
admitted. At admission, select a current pending pin with no other live
attempt for that source revision. A slot stays occupied until the owned
worker and its outstanding operations have settled. A reused slot has
a new generation. A delayed message from its previous occupant cannot
drive the new attempt, even if the experience and its revision match.

## Corrections, cancellation, and capacity

Accept a valid newer source observation even when every worker slot is
occupied. The correction obsoletes the older attempt for scheduling
purposes. Request cancellation of its backend work and suppress future
effects from that attempt's results. A corrected revision may start in any
free slot before the superseded attempt finishes cleanup. Other experience
revisions can continue independently. An explicit retry or configuration
change can retire an attempt even when its source revision is unchanged.
An already-issued publication follows normal storage settlement and readback.

Use one positive finite capacity for admitted attempts. Keep control messages
and completion notifications serviceable when admission is full. When a slot
is available, select eligible work fairly, so repeated scans cannot skip a
continuously eligible revision forever while slots keep becoming available.
The progress guarantee is conditional on an available slot. If every slot is
occupied indefinitely, corrections and cancellation requests still take
effect, and further backend work waits for capacity. Cancellation means
stopping and cleaning up the owned operation. It does not mean counting a
worker as gone when only its coordinator entry changed.

## Publication and restart

Before forwarding a review submission, check the attempt and its current
source revision again. If the source changes after forwarding, the existing
[review transaction](ReviewRecord.lagda.md) checks both source and review
revisions at publication. The coordinator does not substitute local state for
that transactional check.

Number submissions within an attempt. A typed refusal for the outstanding
submission can return the same current attempt to evaluation with the refusal
as correction feedback. This transition requires evidence that the exact
submission was refused without a durable write. A refusal before publication
or a settled rollback can supply that evidence through the existing
[transaction protocol](LearningTransaction.lagda.md). The service binding must
match the refusal to the attempt and submission that issued the request.
A delayed refusal for an earlier submission or an older source revision
cannot resume the attempt. A transport failure or an unusable reply leaves
the publication uncertain and requires readback.

If the process dies after a commit but before receiving the reply, start from
PostgreSQL and its existing pending selection on restart. An observed commit
for the exact pin supplies confirmation and needs no replay. A changed source
re-enters selection on its own pin. A valid observation that is still pending
can be reconsidered under the ordinary hold and retry policy. An unavailable
or malformed readback supplies no permission to resend an uncertain
publication. There is no persisted in-flight worker to resume.

The [coordination model](JudgeCoordinator.lagda.md) specifies admission, the
finite slot pool, message transitions, and readback decisions. Worker cleanup
evidence, fair dispatch under recurring capacity, and the binding of these
transitions to the host remain implementation obligations.

When revision five arrives during review of revision four,
scheduling must retain the newer observation.

Ignoring arrivals for busy experiences reduces bookkeeping but
can miss a correction.

Imagine two backend calls that finish in reverse order. Serializing whole calls
would simplify ownership but one stalled provider would delay every correction.
Serializing just the decisions leaves the calls concurrent. The distinction is
visible in the two complementary modules. Follow `JudgeCoordinator` for admission
and cell ownership and `JudgeHostCoordination` for the obligations of the host
during recovery and shutdown.

This short module imports the coordinator. Importing them adds no fairness proof. In
particular, showing that a free slot may be used cannot establish when a scheduler
will give a waiting observation its turn.

```agda
{-# OPTIONS --safe #-}
module Mimir.JudgeCoordination where

import Mimir.JudgeCoordinator
```
