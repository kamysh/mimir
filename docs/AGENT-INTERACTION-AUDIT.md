# Agent interaction and recovery audit

The judge must be able to say what prevents progress and obtain the information
needed to continue. It must not turn missing tool calls into a claim that a
review is finished. Completion belongs to the application and requires a
database receipt.

This audit follows requests through the public entry points, decoding, model
instructions, adapters, dispatcher, database publication, cleanup, repair and
notification. The source inventory covers the Rust application, verification
tools, Bash launchers and workflow definitions. The numerical algorithms and
third-party libraries are not re-proved here. Structural coverage is not a
proof that Rust implements every Agda statement.

## Findings addressed by the interaction change

| Gap | Consequence | Enforcement and verification |
| --- | --- | --- |
| A harness could return only tool calls, while instructions required questions and explanations. | A judge lacking a supporting passage could not express the required question. | One Rust declaration defines message fields, schemas and instructions. The coverage checker compares it with the Agda declaration. |
| An empty call list or provider end-of-turn flag meant “done.” | An unfinished investigation entered missing-submission recovery without an explanation. | There is no `Done` action. Completion is an explicit message with an explanation and database readback. Empty and malformed responses return correction guidance. |
| Native API text was ignored. | An explanation or question could disappear before dispatch. | Text is decoded against the same message contract as native function arguments. Unstructured prose receives correction guidance; its intent is never guessed. |
| Message kinds had no exhaustive application handlers. | Adding a way to speak did not require adding a continuation. | Closed Agda and Rust message types require handlers for every constructor. Adapter restart and pending-message inspection are required methods. |
| A saved review stopped dispatch before remaining messages. | Later explanations or questions in the same response could be discarded. | Pending messages are delivered before ending the interaction. A question remains actionable even when the review was already saved. Answering that question does not submit another review. |
| A fresh attempt could reuse a conversation for the same experience UUID. | Cleanup did not ensure a restart from the original source. | Every selected attempt explicitly resets its adapter. User answers are fresh source information; old tool queues are discarded. |
| History was shortened at 64 KiB per entry and 256 KiB overall. | Evidence and previous answers could vanish without a user decision. | Replay keeps complete entries and complete history. No replacement work or result cap is introduced. Provider capacity errors retain their normal recovery path. |
| JSON objects were decoded into maps before repeated fields were checked. | Conflicting message kinds or recipients could be silently overwritten. | The existing MCP duplicate-field decoder is shared with both judge transports and tool-argument decoding. |
| A background question had no answer path. | The operator was asked to construct a review instead of answer the actual question. | The existing repair command displays the question and context, saves the answer in PostgreSQL and restarts from the stored source. A changed question rejects a stale answer. Existing database notifications wake the watcher. |
| Several questions shared one notification identity. | A later question could be suppressed as a repeated alert. | PostgreSQL assigns each question's UUID. Repeated delivery of that question reuses it; a new question gets its own alert. Saving an answer cancels that question's reminders and queues its resolution email without claiming review completion. |

The question record contains the request and user-provided information. It
contains no saved program counter, partial tool queue or execution checkpoint.
An unanswered attempt is cleaned up. Other eligible reviews continue.

## Boundaries checked

| Area | Files and checks |
| --- | --- |
| MCP admission and dispatch | `crates/mcp/src/main.rs`, `learning.rs`; closed operation catalogue, repeated fields, required and unknown fields, typed correction replies, database recovery replies. |
| Shared request decoding | `crates/core/src/json_input.rs`; nested repeated fields are rejected before map construction. |
| Judge instructions and transports | `judge/interaction.rs`, `contract.rs`, `review-guidance.txt`, `harness.rs`, `api.rs`. Review content, whole-reply validation, questions, obstacles, provider metadata and tool-result pairing. The older AgentInteraction model does not cover the new review message or its validation. |
| Judge orchestration | `judge/runner.rs`, `recovery.rs`, `watcher.rs`, `config_events.rs`, `mcp.rs`; source pinning, correction feedback, final readback, fresh attempts, owned children and work notifications. |
| Operator interaction | `judge/repair.rs`, `cases.rs`, `notification.rs`, `diagnose.rs`, `state.rs`, `transcript.rs`; immediate actionable questions, durable answers, changed source or question, restart, delivery ownership and failed-review transcripts. |
| Business publication | `core/src/lib.rs`, `learning.rs`, `store.rs`, `store/learning.rs`; supported belief and review publication, document replacement, deletion and transaction boundaries. |
| External work | `core/src/embed.rs`, `judge/process.rs`; cancellation ownership, external model constraints, complete input and diagnostic handling. |
| Mail | `notifications/src`; configured delivery policy, independent worker, durable outbox and retry status. Its approved configuration parameters are preserved. |
| Verification and releases | `scripts/test-isolated.sh`, `scripts/lib/isolated-environment.sh`, `tests/support`, adapter/database fixtures, `tools/qa`, release workflows; isolation, ownership, output retention and contract coverage. |

## Follow-up fixes

### Complete failure evidence without repeated log output

`judge/process.rs` now retains complete failed subprocess streams, with no
65,536-character cutoff. Provider-limit classification preserves that captured
failure instead of replacing it. The failed-review event contains the streams
once and follows the existing PostgreSQL transcript publication path. Error
summaries contain the exit status and any recognized provider explanation,
without copying raw streams into ordinary logs or notifications. Explicit
diagnostic inspection displays the captured streams under readable headings.

Focused regressions exercise a real failed subprocess with both streams longer
than the former cutoff, provider classification without evidence loss, transcript
serialization and complete diagnostic rendering.

### Automatic removal of private test builds

`scripts/test-isolated.sh` removes its private `target` and `eval-target`
directories on success, failure and interruption, including failed cache
copying. The shared source cache remains untouched. Command output, exit
records and the run result remain available; the result records whether build
cleanup succeeded. An interrupted running check also gets its exit record.

The regression invokes the real runner with offline command substitutes for
success, failed copying, interrupted copying, an interrupted running check and
failed build removal. It checks truthful cleanup results, retained logs and shared-cache preservation. A
separate check confirms that a target symlink cannot delete its destination.

### All service creation helpers use supported publication

`MimirService::add_belief`, `add_belief_in_project` and
`add_independent_belief` now require a selected supporting passage and delegate
to `publish_supported_belief`. The latter validates provenance where supplied,
prepares the embedding, then publishes the belief, vector and zero-weight source
link atomically. PostgreSQL generates the stored belief's UUID. The old
write-first helper, automatic similarity-based source attachment, candidate
count of 20 and similarity threshold of 0.80 are removed from this path.

This changes the Rust library signatures. The scoped and unscoped convenience
methods take the passage UUID; independent publication takes a belief draft,
provenance and the passage UUID. MCP and CLI requests already use supported
publication and need no interface change. Tests intentionally needing old or
unsupported data now use the shared, test-only `SeedLegacyBeliefs` fixture.
That fixture inserts through the store in the disposable database and does
not exist in the production service API.

The database regression checks all three helpers with absent, failing, empty
and invalid embeddings. Each unsuccessful request leaves no belief. Successful
requests keep the supplied probability and confidence and record exactly the
selected passage with zero evidence weight, even when another passage has
an identical embedding. The existing publication rollback regression and
affected paging and semantic-ranking fixtures are checked separately.
The initial combined run exposed a global belief left by the new publication
test. The test now deletes its own published beliefs and document. The corrected
publication test followed by semantic ranking passes in one fresh database;
the earlier rollback and paging checks also passed. Both runs removed their
owned containers and private binary copies, retaining logs and exit records.

### MCP deadlines replaced by explicit lifetime and cleanup rules

The five-second connection deadline and disconnect drain are removed. Input
closure stops new admission and drains accepted requests in order. A matching
MCP cancellation or a broken reply pipe stops the active request instead.
Cancellation releases owned work before the next request or transport exit;
it sends no response for the cancelled request. Completed transactions remain
committed, while private uncommitted work rolls back.

`McpRuntime.agda` now distinguishes input closure from reply loss, retains the
whole queue and requires a matching cleanup event to leave a stopping state.
Its general laws cover queue preservation, input closure, unrelated
cancellation and mandatory cleanup. `McpRuntimeComposition.agda` carries these
control events separately from certified business execution and response
delivery. Neither module introduces elapsed-time failure transitions.

Rust's connection owner tracks the driver tasks opened within MCP requests,
including migration startup. Cancellation drops the active future and its
owned embedding worker, sends PostgreSQL cancellation to owned connections,
discards those connections and joins their stopped driver tasks. The opaque
`ReleasedConnections` receipt can be constructed only by that cleanup path.
Ordinary session closure also joins its connection tasks. No execution
checkpoint or unfinished-operation database record is added.

The transport keeps partial incoming frames across completed calls and ignores
unrelated notifications without adding them to the request queue. Reply-pipe
monitoring uses OS readiness events, including both error and write-closure
events, rather than a timer or a writable-pipe busy loop.

Verification covers a pending connection after 60 seconds of virtual time,
ordered draining after slow work, partial frames, matching and unrelated
cancellation, and healthy/broken reply pipes. Isolated PostgreSQL tests exercise
the actual MCP binary during a migration-lock wait and verify rollback of
private writes, preservation of whole commits and the next queued response.
The cleanup receipt treats PostgreSQL rollback on connection release as an
external database guarantee; it does not prove PostgreSQL or the OS kernel.

## Remaining findings

These are findings, not claims that the whole application is verified.
No additional GitHub issues are created by this audit.

### Approved reconnection pacing and quiet outage reporting

`judge/watcher.rs` uses the explicitly approved five-second database reconnect interval.
This is distinct from provider-declared reset times and configured mail
delivery parameters. It spaces new connection attempts after an outage;
it does not expire a running operation.

Removing the wait alone would rapidly repeat failed connections. A disconnected
subscriber cannot receive a database work notification. The approved policy
tries immediately after a live loss, then approximately twelve times per minute,
with at most five seconds of additional recovery-detection delay. There is no
attempt cap or operation deadline, and no new configuration requirement.

The composed dispatcher reports an outage once and requires database readback
before reporting recovery. Configuration reloads and explicit retries do not
reset the episode. The shared notification contract queues failure mail
immediately, reminders at elapsed 1, 8 and 24 hours and daily thereafter,
and one recovery email. Pending deliveries keep their configured SMTP budget;
missed reminder times coalesce into one message. Repeated delivery errors are
logged only when their status changes. Delivery bookkeeping survives restart;
it is not a checkpoint for unfinished review execution.

Focused verification of this policy: 28 notification tests passed, including
the elapsed reminder schedule, restart, coalescing, immediate recovery and
preservation of exhausted SMTP budgets. All 76 judge unit tests passed (five
database-dependent checks were not selected). The real watcher test passed
against an owned disposable PostgreSQL: repeated connection failures and
explicit retries retained one outage report; three outages each produced
exactly one readback-confirmed recovery report. Its container and copied
build artifacts were removed. Rust warnings and structural coverage passed.
The changed safe Agda modules were checked interactively with no warnings,
open goals or constraints; aggregate Agda verification was not run. These
results concern local source and fixtures, not installed services or inbox
delivery.

## Proof and verification limits

Verification of this change includes the composed judge protocol in Agda with
no warnings, open goals or constraints; Rust warnings-as-errors checks; the
judge unit tests; the four process/database recovery tests; all five
database-dependent judge checks; and the maintained Claude, Codex and command
adapter fixtures. The shared decoder, MCP admission and correspondence checker
also have focused passing checks.

The process/database checks verify both answering before publication and
retaining a question after publication. The latter is answered without writing
another review. Failed test attempts exposed a fixture configuration mistake
and a missing SQL parameter cast; both were corrected before the passing run.
Owned database containers and copied build artifacts were removed. Complete
command output and exit statuses were retained. No live model account or
production database was used.

Agda checks the conversation and cleanup contracts. The correspondence checker
checks the shared vocabulary, fields and instructions. Rust tests exercise the
adapters and dispatcher, including real processes and an isolated PostgreSQL.
No generated Haskell or numerical reference implementation is involved.

These checks cannot establish that an external model will cooperate, that a
natural-language claim is true, or that an unavailable provider will recover.
They require explicit representation, correction, recovery ownership and
completion evidence at the application boundary. Live provider accounts,
installation and service activation are separate verification stages.
