# Mimir learning runtime

The experiential judge is part of the Rust `mimir` CLI. Configure it with
`[judge]` and `[llm]` in `~/.config/mimir/config.toml` (or pass `--config PATH`).
Keep that file and its directory private if it contains credentials. See
`config.example.toml` for the supported settings.

## Updates and failures

Run `mimir config check` after each binary update. Existing configurations need
`config_version = 1` and `[logging].directory`; use
`mimir config upgrade --log-directory "$HOME/.local/state/mimir/logs"` to add
these while preserving other settings. Restart the judge watcher after
updating its binary. An old running process continues to use its old code.

When an email reports a failure, run `mimir judge diagnose` on that computer.
See [operations and troubleshooting](../docs/operations.md) for exact recovery
steps, bounded log retention and private diagnostic handling.

## Configure the judge watcher

The service runs `mimir judge watch` from the installed CLI. It manages model
subprocesses and starts work when the database reports a pending experience.
Configuring skills and startup reminders does not configure the judge.

Set `workers = 1` under `[judge]` for sequential reviews. The default is four
concurrent reviews per coordinator. Workers start as work becomes available.
Choose a count your model and machine can handle. Each active review can
start a separate backend process. `batch_size` controls selection separately,
so a single worker can process multiple reviews in sequence.

Run `mimir config check` to see the worker limit, including the default when
omitted. Both this command and `mimir judge check-config` warn on standard
error when judge settings pass validation. The warning leaves the success
exit code and the judge command’s JSON unchanged. For example, four active
reviews can use eight connections across the judge and its MCP processes,
with additional connections needed for the watcher and other clients.
Restart the watcher after changing the setting.

For an agreed Claude Code setup, merge these sections into the existing private
Mimir config. Preserve its database, embedding, notification and other settings.
Choose a model actually available to the authenticated Claude account:

```toml
[judge]
# workers = 4 # Concurrent reviews (format range 1 to 65535). Use 1 for sequential reviews.
# Warning: Each active review can use two PostgreSQL connections. Leave capacity
# for the watcher, other clients and spikes in demand. The safe worker count
# depends on your database settings and peak usage. Offline validation cannot
# verify available capacity.
# batch_size = 5 # optional positive selection; omit for all pending experiences
mcp_command = "/ABSOLUTE/HOME/.local/bin/mimir-mcp"
mcp_args = []

[llm]
backend = "claude-code"
model = "YOUR_MODEL"
```

For an agreed Codex setup, keep `[judge]` above and use this `[llm]` section
instead. Use the model and effort selected for the authenticated Codex account;
do not substitute models merely because another one is newer:

```toml
[llm]
backend = "codex"
model = "YOUR_CODEX_MODEL"
reasoning_effort = "medium" # use the selected effort, or omit for the CLI default
```

Check Codex authentication with `codex login status`; use `codex login` when
needed. The job's `PATH` must resolve the intended `codex` executable. A
successful harmless `codex exec` request verifies model access without creating
an experience or review. OpenAI/Codex authentication does not authenticate GitHub
or Claude Code.

Set the config directory to `0700` and the config file to `0600`.
Check the selected client's authentication and network access before scheduling.
For Claude Code, `claude auth status` reports account status; `claude auth login`
renews an expired login. A successful `mimir stats` or MCP registration does not
verify the model account. Never copy credentials into the plist or disable TLS
verification to get a test to pass.

If Claude reports `UNABLE_TO_GET_ISSUER_CERT_LOCALLY`, configure its trusted CA
bundle with `NODE_EXTRA_CA_CERTS` in the job environment. Use a verified existing
bundle appropriate to this machine (for example `/etc/ssl/cert.pem` when that
bundle contains the required trust roots). Test a harmless Claude request with
that same environment, model and authentication before claiming model access.
See [Claude network configuration](https://code.claude.com/docs/en/network-config).
Do not silently substitute a different backend or model on an access failure.

### macOS launchd

Inspect any existing job with this label before replacing it. When replacement
is authorized, unload its registration and remove the superseded job definition
and task-specific launcher before starting the judge watcher.
Preserve unrelated jobs, application data and credentials. Create
`~/Library/LaunchAgents/org.mimir.judge.plist` using literal absolute paths:

```xml
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>Label</key><string>org.mimir.judge</string>
  <key>ProgramArguments</key><array>
    <string>/ABSOLUTE/HOME/.local/bin/mimir</string>
    <string>judge</string><string>watch</string>
    <string>--config</string><string>/ABSOLUTE/HOME/.config/mimir/config.toml</string>
  </array>
  <key>WorkingDirectory</key><string>/ABSOLUTE/HOME</string>
  <key>EnvironmentVariables</key><dict>
    <key>HOME</key><string>/ABSOLUTE/HOME</string>
    <key>PATH</key><string>/ABSOLUTE/HOME/.local/bin:/usr/local/bin:/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin</string>
  </dict>
  <key>RunAtLoad</key><true/>
  <key>StandardOutPath</key><string>/ABSOLUTE/HOME/.local/state/mimir/judge.log</string>
  <key>StandardErrorPath</key><string>/ABSOLUTE/HOME/.local/state/mimir/judge.log</string>
</dict></plist>
```

Include the actual directory from `command -v claude` or `command -v codex`,
as appropriate, in `PATH`; Nix/Home Manager
commonly uses `/etc/profiles/per-user/YOUR_USER/bin`. Add `NODE_EXTRA_CA_CERTS`
only when the verified network setup requires it. launchd does not inherit shell
exports. No credential value belongs in the plist.

Create the private state directory, validate and load the job:

```sh
mkdir -p "$HOME/.local/state/mimir" "$HOME/Library/LaunchAgents"
chmod 700 "$HOME/.local/state/mimir" "$HOME/.config/mimir"
chmod 600 "$HOME/.config/mimir/config.toml" "$HOME/Library/LaunchAgents/org.mimir.judge.plist"
plutil -lint "$HOME/Library/LaunchAgents/org.mimir.judge.plist"
mimir judge check-config --config "$HOME/.config/mimir/config.toml"
launchctl bootstrap "gui/$(id -u)" "$HOME/Library/LaunchAgents/org.mimir.judge.plist"
launchctl print "gui/$(id -u)/org.mimir.judge"
```

For a previously loaded job, `launchctl bootout "gui/$(id -u)/org.mimir.judge"`
must precede bootstrap. While the service is running, it has a stable PID.

### Verify the judge watcher

A registered job or valid config is not a completed model review. When a live
bounded batch is authorized, start the actual service and inspect its report:

```sh
launchctl kickstart "gui/$(id -u)/org.mimir.judge"
launchctl print "gui/$(id -u)/org.mimir.judge"
tail -n 30 "$HOME/.local/state/mimir/judge.log"
mimir judge status
```

Check the watcher state and `mimir judge status` after startup. An empty scan
should finish without a model call. It verifies config, MCP and database access,
but does not verify provider authentication or model/review behavior. For a
nonempty batch, verify committed database review receipts. Do not manufacture
an experience merely to make an installation test write to memory. Use
`mimir judge diagnostics` for a failed batch, and report authentication, network,
model and review failures separately. Keep the installation incomplete
when a required account or permission step remains unresolved.

## Runtime behavior

`mimir judge check-config` validates settings locally. `mimir judge watch` owns
the judge on the machine, including across different state directories.
The watcher scans on startup and on PostgreSQL work notifications.
`mimir judge repair` sends the operator’s correction to the watcher. Use the
same configuration scope and state directory when opening a repair. An empty
queue waits for database notifications and makes no model call. A temporary connection failure or lost
subscription triggers immediate reconnection, with subsequent failed attempts
spaced five seconds apart. The
watcher checks pending work immediately after resubscribing. Failed attempts
release owned work. When a failure needs a repair, edit the configuration or
send `kill -HUP WATCHER_PID` after correcting the reported problem.
`mimir judge status` summarizes the last recorded watcher state and batch.
Use `mimir judge status --json` for automation or `mimir judge diagnose` for
repair commands and the ID of a retained failure trace. `mimir judge diagnostics` reads the first
failure trace of the current incident; `--list` shows retained attempt IDs and
`--id UUID` selects a specific attempt. The private trace records ordered model
requests, tool requests and outcomes, cumulative model-request and tool-attempt counts, and the final
failure reason. It retains complete attempts, events, selected IDs and diagnostic
details without count or size cutoffs. Later successful runs do not erase an earlier
failure trace. The database review receipt is authoritative; a local status
snapshot or model claim does not establish completion. The runner restricts
tool calls to the selected experience and project.
After a committed review, it checks the pinned database revision and finishes
that item without requiring a separate model "done" turn. A failed or interrupted run leaves the revision pending for the next run and reports a
bounded `block_reason` without exposing provider or experience text.

The `claude-code`, `codex`, and `command` LLM backends are implemented. Claude
Code and Codex use explicit CLI flags for structured output and isolation, and
reject installed versions whose help lacks required flags. Each model turn is
one subprocess owned by the judge. Mimir imposes no review deadline, model/tool
request quota, or subprocess input/output size ceiling. An invalid reply gets one
correction opportunity as described below.
Ctrl-C or SIGTERM stops active `run` and `watch` work, including model/tool waits; it cleans up
its owned model and MCP children. Provider-native limits still apply.
Select the model with `[llm].model`; for Codex, optional
`[llm].reasoning_effort` passes an explicit effort to each invocation. Omitting
it leaves Codex's normal default in effect. Model-specific effort support is
checked by Codex at runtime.

Codex runs with `--json` and reads its structured answer from
`--output-last-message`; Claude Code uses `--output-format json` and reads the
structured reply from that wrapper. Codex's human-readable mode echoes the prompt
to stderr, so it is unsuitable for the judge's potentially large history payloads.
Subprocess stdin, stdout and structured answer files are read completely. Stderr
is continuously drained, with only 64 KiB retained for diagnostics; a noisy
stderr stream does not fail useful work. MCP frames and notification sequences
have no Mimir-imposed byte/count ceiling. Model call arrays are executed in order,
with one result per call. Successful process output alone never acknowledges a
review; the database-receipt rule remains in force.

After updating, run `mimir config check`. Retired `[llm]` settings
`timeout_seconds`, `max_calls`, `max_output_tokens`, and `max_budget_usd` are
rejected with migration instructions. `mimir config upgrade` removes those four
settings, preserves the other settings and comments, and creates no backup.
Run `mimir config check` again, then restart your existing application process.
No service definitions need changing. Batch/page sizes remain caller-selected
positive work granularity, with no arbitrary upper bound in the learning APIs.

Review and experience content, source records, extracted items, predictions,
assessment references, candidate declarations and text fields have no application
size/count ceilings. Required fields, exact quotations, numeric domains,
provenance, unique identities, transactions and revision checks remain enforced.
Native integer/storage limits can still produce explicit errors. Complete batch
state is retained; private diagnostic history and operational logs remain bounded.
Legacy diagnostic files load, but their remaining-budget values are not presented
as cumulative work counts: new count fields are absent for old records.

The `api` backend requires an explicit model, provider, and API key. OpenAI
Responses calls use stateless `store: false`
requests and replay response output, including encrypted reasoning items, with
function results. Anthropic calls replay signed thinking/content blocks unchanged
and pair each `tool_result` with its `tool_use` ID. Multiple calls in one provider
response are executed one at a time through the same scoped host gate. Provider
redirects, incomplete responses and provider errors block the run. Malformed tool
arguments return correction feedback. Transport bodies are read completely. `watch` supplies recurring local polling; no service or timer is installed
by the source change. The Step 11 Codex comparison exercised live judge calls,
but the new watch mode and API-provider accounts have not been exercised live.

The other API providers use non-streaming Chat Completions and function tools.
The host replays accepted assistant messages before their tool results, retaining
DeepSeek `reasoning_content` and Gemini tool-call thought signatures. A provider
or model that rejects those requests fails the review; Mimir does not substitute
another model. OpenAI Responses and Chat Completions omit optional output-token
limits. Anthropic Messages requires `max_tokens`: Mimir obtains the configured
model’s actual capacity from `GET /v1/models/{model_id}` and caches it for that
adapter. Missing or invalid capacity metadata is an explicit provider error.
Choose a model that supports function tools.

| `llm.provider` | Default API base | Protocol and local verification | Live account |
| --- | --- | --- | --- |
| `openai` | `https://api.openai.com/v1` | Responses fixture | Not checked |
| `anthropic` | `https://api.anthropic.com/v1` | Messages fixture | Not checked |
| `openrouter` | `https://openrouter.ai/api/v1` | Chat fixture; explicit model, `allow_fallbacks=false`, `require_parameters=true` | Not checked |
| `deepseek` | `https://api.deepseek.com` | Chat fixture; replay `reasoning_content` | Not checked |
| `zai` | `https://api.z.ai/api/paas/v4` | Chat fixture; accepts documented object-form function arguments | Not checked |
| `gemini` | `https://generativelanguage.googleapis.com/v1beta/openai` | Chat fixture; replay thought signatures | Not checked |
| `openai-compatible` | Required `llm.base_url` | Generic Chat fixture; actual endpoint/model support varies | Not checked |

OpenRouter disables fallback after choosing an upstream provider, but without
an upstream pin it may choose a different compatible provider on another turn.
Mimir sends no `models` fallback list or retry to a different model. A
provider's own internal retries are outside Mimir's control. The transport
assumes standard Chat Completions function tools and fails closed on missing,
malformed, or partial tool responses. API bases may be overridden with
`llm.base_url`; only the explicit compatible endpoint requires it.

Protocol references: [OpenRouter routing](https://openrouter.ai/docs/guides/routing/provider-selection),
[DeepSeek chat and thinking](https://api-docs.deepseek.com/guides/thinking_mode/),
[Z.ai chat](https://docs.z.ai/api-reference/llm/chat-completion), and
[Gemini OpenAI compatibility](https://ai.google.dev/gemini-api/docs/openai).

Notifications live in the reusable Rust `mimir-notifications` crate. A component
submits a source, incident key, and failure code with a short safe summary, or
a recovery event. It may also provide bounded, validated email details that
are stored with the pending alert for retries. The judge supplies the project,
failure reason, selected experience IDs, result counts, and diagnostic ID. On
recovery it reports the earlier failure and distinguishes affected reviews
confirmed by a later completed batch from reviews whose completion is
unverified. An idle queue closes the alert episode but does not prove that a
specific review completed. Email excludes belief contents, model output, tool
arguments and responses, and credentials. Each incident has independent
failure suppression, recovery and pending delivery. The crate owns
`notification.lock` and a private atomic `notification-outbox.json` in the Mimir
state directory; other components can use the same crate and directory without
depending on the judge. `judge watch` saves pending messages and owns background
delivery. Use its `--config` and `--state-dir` when requesting repairs. A stalled mail
server cannot stop reviews. Correct failed delivery settings and edit the
configuration or send SIGHUP to retry. Delivery uses the configured
`timeout_seconds`, `retry_seconds` and `max_attempts`. Daily reports require `[email].daily_report_at = "HH:MM"`; no time is
chosen when unset. A skipped local time uses the first valid time afterward;
a repeated local time delivers once, at its first occurrence.

With `[email].enabled=true`, password, OAuth2, or unauthenticated SMTP uses the
configured relay with required STARTTLS or implicit TLS and certificate
verification. OAuth2 refresh uses Google's or Microsoft's fixed HTTPS token
endpoint and `lettre`'s XOAUTH2-only SMTP authentication. The private
`notification-oauth.json` file caches access and rotated refresh tokens under
a separate OAuth lock. A changed account, client, tenant, scope, client
secret, SMTP host, or bootstrap refresh token is refused rather than silently
reusing the previous cache. Notification status is separate from the judge's
database-confirmed learning status: `disabled`, `not_needed`, `sent`,
`retry_pending`, `auth_required`, `exhausted`, or `unavailable` for a local
state failure. A failed email cannot undo a committed review.

OAuth setup is a separate account action: register a client, grant the SMTP
scope with offline access, and put the resulting refresh token in the private
config file. Mimir does not open a browser or obtain initial consent. The
examples below replace the password settings in `config.example.toml`; use
one provider at a time and select the SMTP host for your account.

Google Gmail example:

```toml
[email]
enabled = true
host = "smtp.gmail.com"
port = 587
tls = "starttls"
from = "you@gmail.com"
to = ["you@gmail.com"]
username = "you@gmail.com"
auth = "oauth2"

[email.oauth]
provider = "google"
client_id = "YOUR_CLIENT_ID"
client_secret = "YOUR_CLIENT_SECRET" # omit only if your client has none
refresh_token = "YOUR_INITIAL_REFRESH_TOKEN"
scope = "https://mail.google.com/"
```

Microsoft 365 example:

```toml
[email]
enabled = true
host = "smtp.office365.com"
port = 587
tls = "starttls"
from = "you@example.com"
to = ["you@example.com"]
username = "you@example.com"
auth = "oauth2"

[email.oauth]
provider = "microsoft"
client_id = "YOUR_CLIENT_ID"
client_secret = "YOUR_CLIENT_SECRET" # omit only if your client has none
refresh_token = "YOUR_INITIAL_REFRESH_TOKEN"
tenant = "common" # or the registered tenant ID
scope = "https://outlook.office.com/SMTP.Send offline_access"
```

Keep `~/.config/mimir` at mode 0700 and `config.toml` at mode 0600. The state
directory and its token file must also remain private. The judge uses
`--state-dir`, then `$XDG_STATE_HOME/mimir`, then `~/.local/state/mimir`.
After a refresh-token
rotation, the state file contains the current token while the config still
contains the initial token; do not delete that state file expecting the initial
token to remain valid. If account settings or consent change, obtain a new
refresh token through the provider's authorization flow and deliberately reset
the old OAuth cache after preserving any token you may still need. Token
refresh is not an atomic transaction with the provider: if the provider rotates
its token and the local state write fails, Mimir blocks SMTP, but recovery may
require a new authorization if the provider invalidated the previous token.
Token revocation, expired consent, malformed responses, and changed account
identity surface as `auth_required`. Network/server failures remain retryable. A rejected
cached access token is cleared without losing the refresh token, then refreshed
and tried once more. No live Google or Microsoft account has been verified.

Provider references: [Google SMTP XOAUTH2](https://developers.google.com/workspace/gmail/imap/xoauth2-protocol),
[Google offline refresh](https://developers.google.com/identity/protocols/oauth2/web-server),
[Microsoft SMTP OAuth](https://learn.microsoft.com/en-us/exchange/client-developer/legacy-protocols/how-to-authenticate-an-imap-pop-smtp-application-by-using-oauth/),
and [Microsoft refresh-token rotation](https://learn.microsoft.com/en-us/entra/identity-platform/v2-oauth2-auth-code-flow).

Each complete message is persisted before SMTP; a fresh delivery attempt
reuses its Message-ID. Mail uses the configured `timeout_seconds`,
`retry_seconds`, and `max_attempts`. Temporary failures retry automatically
when their configured delay expires, even without new reviews or messages.
Exhausted messages remain saved and are reported as needing attention.
Failure mail is queued immediately. An unresolved incident is repeated at
elapsed 1 hour, 8 hours, 24 hours, then every 24 hours from its first failure.
One recovery message is queued when the component confirms recovery; future
reminders stop. Restart preserves the schedule. Missed reminders coalesce
into one current alert rather than a backlog burst. A reminder cannot replace
a pending or exhausted delivery or reset its SMTP attempt budget. Database
retry checks do not generate repeated log entries, and a recovered database
must pass readback before its recovery email is queued.
Network delivery runs separately from review work. SMTP acceptance means the
relay accepted the message, not that it reached an inbox. A crash after relay
acceptance and before the final outbox write may cause a duplicate; a crash
before sending leaves the complete message pending for a fresh attempt.
The Tokio SMTP transport reports success after the server accepts DATA; a subsequent QUIT
failure does not turn that accepted message into a failed send. All SMTP tests
use loopback fixtures and generated test certificates; no external mail was
sent.

The custom `command` backend runs the absolute executable from `llm.command`
with the literal `llm.args`. It receives one JSON object on stdin containing
`instructions`, the pinned `experience`, the allowed `tools` with their schemas,
prior `history`, `response_schema`, `protocol`, and an `example`. It writes a
single JSON object to stdout. For example, a review of a simple observation
with no additional learning changes can return

```json
{"message":{"kind":"review","rationale":"The recorded test passed on the corrected input.","changes_json":"{}"},"following_messages":[]}
```

**Custom adapter migration.** Replace calls to `review_experience` with the
`review` message above. Put the explanation in `rationale` and encode the
optional review fields as a JSON object in `changes_json`. For example,
assessments, candidates, and source coverage go in that object. The instructions
supply their schema and evidence requirements. Mimir supplies the experience ID,
source revision, reviewer and expected review revision. It validates the whole
reply, saves the review and checks the database receipt. During manual repair
the adapter receives `prepare_review` instead. Returning a draft cannot save it.

For evidence reads, send one or more `call` messages with an advertised
`name` and an object encoded as a string in `arguments_json`. Put the first in
`message` and the rest in `following_messages`. Review the results in the next
turn. Native providers can use their read functions and return the review
message through `mimir_interaction`.

Use `question` with nonempty `question` and `context`, or `obstacle` with
nonempty `reason` and `requested_remedy`, when a fact or decision is missing.
Set `recipient` to `user`. A review can include one follow-up question.
Standalone explanations, completion claims and requests for the host to submit
a review are invalid.

If any part fails validation, Mimir rejects the entire reply and returns
`invalid_judge_reply` with the reason in the next turn. A second invalid reply
leaves the experience pending. The watcher records the error locally and
continues with other sources. Changing the source revision or restarting the
watcher allows a fresh attempt. No review, repair case, failed transcript or
operator alert is created for the invalid reply.

An unanswered question or obstacle opens a specific dialogue using the existing
repair command and immediate notification. The command displays the question
and context, asks for an answer, and stores it in the existing PostgreSQL repair
record for that source revision. The failed attempt is discarded. A fresh
attempt reads the original source and the user's answers. No partial execution
is resumed, and other eligible reviews continue while an answer is awaited.

The executable returns messages to Mimir. Mimir keeps the accepted conversation
history and supplies validation feedback for rejected messages. Provider capacity failures use the
normal recovery path. Owned per-turn temporary files are removed afterward.

`tests/judge-adapters.sh` verifies the three adapters with local fake executables
and an isolated database, including malformed output and descendant cleanup.
Rust API tests use local HTTP fixtures and an isolated application-role database
to check continuation and review receipts. Neither suite invokes live model
accounts. The experimental evaluator under
`tests/eval/` is a separate Rust/Bash tool, not the learning runtime.
