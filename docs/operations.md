# Operating and troubleshooting Mimir

For Mimir 5.1.0, follow the [coordinated upgrade](releases/5.1.0.md)
before starting the watcher. A rejected or duplicate proposal is final.
A first submission can disappear without a review, and a discarded correction
leaves the accepted revision unchanged. Use diagnostics for technical
failures. Do not open a repair to supply missing evidence for a rejection.

After **every binary update**, run `mimir config check`. The source installer
does this automatically for an existing configuration. Every new CLI/MCP
connection and every judge batch also checks compatibility before contacting
the database or model. Replacing an executable does not replace a running
process: restart the existing judge and reconnect MCP clients after upgrading.
Do not start a second watcher alongside the first.

Configuration format `1` requires these settings, independent of the package
version. `mimir init` writes them automatically using the local state directory.

```toml
config_version = 1

[logging]
directory = "/absolute/path/to/mimir/logs"
```

## Upgrading a configuration file

Run `mimir config help` or `mimir config help upgrade` to review the changes
without reading or editing a file. Use `mimir config upgrade` alone to keep
an existing log directory. If `logging.directory` is missing, supply an
absolute path. Supplying one also changes a different existing directory.

```sh
mimir config upgrade --log-directory "$HOME/.local/state/mimir/logs"
mimir config check
```

Both commands accept `--config PATH`. Otherwise they use `MIMIR_CONFIG`, then
`$XDG_CONFIG_HOME/mimir/config.toml`, then `$HOME/.config/mimir/config.toml`.
The upgrade adds a missing `config_version` and removes obsolete keys from
`[llm]` (`timeout_seconds`, `max_calls`, `max_output_tokens`, `max_budget_usd`)
and `[logging]` (`max_file_bytes`, `retained_files`). It removes
`embeddings.batch_size` only when zero. Omitted defaults such as
`judge.workers` stay omitted.

The command validates the proposed file before atomic replacement and
creates no backup. It preserves credentials and unrelated settings. Inline
comments on updated settings stay with them. Comments from removed settings
become standalone comments at the end of the file. The summary lists added,
updated and removed keys without displaying their values. If the file is
already current, the command validates it and leaves it untouched.
It rejects malformed configurations
and unsupported format versions without overwriting them. Do not manually
lower a newer format version to make an older binary accept it.

`config check` validates optional judge settings when present, without database
or model calls. Graph-only installations do not need `[judge]` or `[llm]`.
With a configured judge, the check prints the effective worker limit.
Each active review can use two PostgreSQL connections. Allow for other
clients and peak demand. The offline warning leaves the exit code unchanged.
Missing or invalid required settings produce a field-specific error. A logging
directory must be writable when starting application work; the offline check
does not create directories. No database schema change is needed for these
operational settings.

## Reading the configuration report

Run `mimir config check` or `mimir config check --config PATH`. After validation,
the command groups settings by section and explains each one. It reads one
snapshot of the selected file. A running watcher may still have older settings.

For example, a judge with an explicit batch size and no worker override shows

```text
[judge]
  workers = 4 [default]
    Maximum simultaneous reviews. Use 1 for sequential processing.
  batch_size = 5 [file]
    How many pending reviews to select at a time.
```

- **File** means the key was supplied, even if it matches the default.
- **Default** means the reader supplied the value. Provider defaults depend on
  the chosen backend. A local encoder always uses its built-in model.
- **Runtime** describes a later decision. For example, PostgreSQL password
  lookup checks a literal password first, then a nonempty `PGPASSWORD`, then
  the password file. The check never reads that file or tests a connection.
- **Inactive** means the feature is disabled or another mode was selected.
  **File ignored** means a supplied setting has no effect in this mode.
- **Unset** means there is no selected value. For example, without
  `retirement.grace_hours` the defeated-belief sweep stays paused.
- **Hidden** protects passwords, keys, tokens, custom API addresses, command
  arguments and mail identities. The report still contains operational details
  such as server names, database roles, project names and local paths. Review
  it before sharing.

This is a human-readable report. Use `mimir judge check-config` for the
judge's JSON validation result. Neither command changes the file.

## MCP request lifetime and cancellation

Mimir does not expire a database connection or startup because it takes more
than five seconds. It waits for completion or an actual connection error.
The client can cancel a pending request, including one waiting for startup.

Closing request input means that no more requests will arrive. Mimir finishes
the accepted requests in order while their replies can still be delivered.
For example, a client can send three requests, close its sending pipe and read
all three replies. Closing input does not discard the active or queued work.

A matching `notifications/cancelled` message stops the active request. A
broken reply pipe also stops work whose caller can no longer receive it.
Mimir releases the request's owned embedding work and database connections
before processing the next request or exiting. The connection ownership covers
startup migration connections as well as ordinary tool calls.

Cancellation sends no reply for the cancelled request, as specified by the
[MCP cancellation protocol](https://modelcontextprotocol.io/specification/2024-11-05/basic/utilities/cancellation).
It does not undo a whole transaction committed before cancellation. Private,
uncommitted work rolls back when its owned database scope closes. A cancelled
connection is discarded, so subsequent requests cannot inherit unfinished work.
No unfinished execution position is saved for later continuation.

## Check file monitoring on macOS

After restarting the judge, inspect the new lines in its service log. An
idle judge can still have failed to register one or both file watches.
`Cannot watch configuration edits` affects automatic reloads.
`Cannot watch the mail outbox` affects wakeups for mail queued by another
process. Neither warning establishes whether a review succeeded.

If both warnings say `Invalid argument (os error 22)`, check the installed
build. Affected builds asked macOS for write readiness on a kqueue. macOS
rejects that request even with correct file permissions. Install a build
with readable-only queue registration and restart the existing agent.
Check the log again from the restart time. For other errors, check the
reported path and permissions under the service account.

## When a review fails

Run this on the computer named in the email:

```sh
mimir judge diagnose
```

It explains the cause, affected experience IDs, confirmed/pending counts,
configuration compatibility, log location, and the recorded watcher version
and current waiting state. It remains usable when configuration validation fails.
A snapshot is historical evidence, not proof that a process is currently alive.
With a custom configuration or state directory, pass `--config PATH` and/or
`--state-dir PATH` to select the same installation as the watcher.

The daily email shows the backlog, the watcher’s next action and a repair
command for each review that needs a decision. If the judge exits unexpectedly,
Mimir checks whether PostgreSQL already saved the review. If the revision is
still pending, the watcher gives other ready reviews their turn and starts
a fresh attempt from the stored source. New arrivals go behind that turn.

When a review needs an operator decision, Mimir queues an alert as soon as the
problem is detected. Its email has the experience UUID, source revision,
explanation, and a repair command. Daily statistics use their configured time.
The watcher owns alert delivery, so a stalled SMTP connection does not delay
other reviews.

Run `mimir judge diagnose` in a terminal. Use ↑ or ↓ to select a case and
press Enter to see why the attempt failed. Tab switches between the cause
and the recorded events. Esc returns to the list and r refreshes it.
Inspection does not invoke a model or save a review. Press Enter on the detail
screen to open the selected repair. For a proposed review, use F2 to inspect
the decision and Ctrl-S to save. Ctrl-Q exits the conversation without saving.

For scripts and direct links the following command remains available.

```sh
mimir judge repair --experience EXPERIENCE_UUID --revision SOURCE_REVISION
```

In the line-oriented interface the judge prepares a draft using the recorded evidence and any answers you
have supplied. The prompt shows the finding, the evidence and the changes
approval would save. Type `a` to save that exact draft. Enter leaves it pending.
A source or review revision change invalidates the draft. A saved answer to a
specific question supplies information to the judge and does not approve a
review. `--retry` starts a fresh preparation and still asks before saving.
`--review PATH` explicitly submits an already prepared review file.

If the judge cannot prepare a valid draft, the command explains the blocker.
For an unavailable model or review tool, restore access or edit its settings,
then choose **verify** to prepare the draft. Use the experience UUID, source
revision, configuration and state directory from the alert.

If PostgreSQL refuses the connection at startup or a work subscription drops,
the watcher reconnects immediately after detecting a lost live connection,
then spaces failed attempts five seconds apart until it reconnects. For example, if
Mimir starts before PostgreSQL after a reboot, the delay avoids a tight loop
and lets work resume automatically. The watcher also detects a disconnect
while it is waiting for repair after a blocked batch. After subscribing,
it immediately checks for work queued during the outage. This timer runs
only while disconnected.
Mimir records and logs the outage once, even when many retries fail or the
configuration is reloaded. A subscription alone does not establish recovery:
a successful database-backed readback closes the outage and is reported once.

With email enabled, a failure queues mail immediately. While the same failure
remains unresolved, reminders are due 1 hour, 8 hours and 24 hours after its
first observation, then every 24 hours. Confirmed recovery queues one recovery
email and cancels further reminders. These elapsed times survive watcher
restarts and are independent of the daily statistics delivery time. After
downtime, missed reminders coalesce into one current message; they are not
sent as a burst. Repeated connection checks produce no additional mail or
log entries. SMTP delivery still uses the configured `timeout_seconds`,
`retry_seconds` and `max_attempts`. A pending or exhausted delivery is retained;
reminders cannot reset its attempt budget. Restore mail delivery and verify
the configured account if that budget is exhausted.

For failures that require a repair, correct the reported problem and edit the
configuration or send `kill -HUP WATCHER_PID` to start a fresh attempt. When
the model provider declares a usage limit with a usable reset time, the
watcher schedules one retry at that time. The report records the provider's
message as `provider_usage_limit`. An HTTP provider can also supply a
`Retry-After` header. Without a recovery signal, a repeated failure opens
the review-specific repair described above.
Configuration changes are observed through file events.

Common cases:

| Cause | Action |
| --- | --- |
| Missing/incompatible configuration | Run `mimir config check`; upgrade missing operational settings as above. |
| PostgreSQL unavailable | The running watcher retries automatically. Check database availability if the condition persists. |
| Invalid model reply | Mimir returns the error to the model. If correction fails, the source stays pending. No user answer is needed. See `mimir judge status --json` for the local error. Custom adapters should follow the [review format](../runtime/README.md). |
| Evidence index rejected | Mimir returns the failed field and expected correction to the model. A second invalid review stays pending without creating an operator case. |
| Historical deadline/request-budget failure | This can appear in retained reports from an older binary. The current judge imposes neither limit. Run `mimir config upgrade`, check configuration, restart the existing application, and inspect a fresh attempt. |
| Tool/database error | Run `mimir judge diagnose` for the cause and next action. Mimir reads the review back to determine what committed. |

Use these commands for the latest outcome and its recovery instructions.

```sh
mimir judge diagnose
mimir judge status
```

`status` shows a human-readable snapshot. Use `mimir judge status --json` for the existing automation output. Failure reports include
the reason and any relevant argument location. Emails contain a plain-English
summary and a concrete next action. Piping `mimir judge diagnose` prints the last recorded status and repair commands. A saved answer and a committed review are reported separately. Report persistent failures at
<https://github.com/kamysh/mimir/issues>, including the summary, version, time
and diagnostic ID. Never include credentials.

## Complete logs and diagnostics

CLI judge events and MCP tracing append complete entries to
`logging.directory/mimir.log` under a process-independent file lock. Mimir
does not truncate entries, rotate files or delete history automatically.
An unavailable log is reported without stopping review work.

The judge logs batch outcomes and actionable failures. Rejected model replies
stay out of PostgreSQL. For other failures it keeps transcripts
only for unresolved review attempts and saves them in PostgreSQL. Use Tab in the
detail screen of `mimir judge diagnose` or run `mimir judge diagnostics --list` to find
the transcript. The list shows PostgreSQL attempts newest first, followed
by older local records in reverse file order. It includes each attempt ID
once. If settings or the database are unavailable, the list explicitly reports
partial results and shows only local attempts. An empty partial list says
nothing about PostgreSQL. The transcript may contain private source text, so review it
before sharing. Successful attempts discard their transcripts. When PostgreSQL
cannot accept a transcript, the watcher reports it as pending and retains it
in memory until it can retry. Pending transcripts are lost if that process exits.

Status, last-failure and runtime reports replace their previous snapshots.
Diagnostics describe the failure in plain language. Add `--json` to retrieve
the raw transcript or a machine-readable list. Historical trace IDs from
the old local file still work.

Mimir does not change a supervisor's own journal or files to which a shell
redirects stdout/stderr. Any external retention policy remains an operator
decision. Configuration errors that prevent opening the log are also printed
to stderr for one-shot commands and recorded in judge state when available.

## Confirm recovery

Check the actual running process after restarting the existing watcher. Then
verify a new report has `confirmed > 0` and the previously affected experience
has a saved review for its current revision. A successful build, configuration
check, installed version string or attempted retry alone does not establish
that the judge works. Ordinary Mimir graph operations remain independent of
the optional judge and of any external agent harness.

### Review limit migration

The judge allows one correction for invalid replies. It imposes no general
deadlines, request quotas, transport-size
caps, or learning-content/count caps. `mimir config check` rejects retired
`[llm]` keys: `timeout_seconds`, `max_calls`, `max_output_tokens`, and
`max_budget_usd`. Run `mimir config upgrade` to remove them while preserving
other settings, then check again and restart the existing application. No
system service changes are required. Stop/cancel remains available through
normal process control and releases owned child processes.

Batch state can contain every selected and deferred revision. Provider and
platform limits remain external constraints;
see the runtime guide for Anthropic’s required native capacity lookup.
