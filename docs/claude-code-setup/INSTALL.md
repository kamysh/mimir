# Agent setup — Mimir for Codex and Claude Code

Mimir helps recover prior decisions, rejected approaches and lessons that would
otherwise be rediscovered. The skill explains how to query and evaluate that
knowledge and preserve useful findings. A startup reminder restores the purpose
of these tools at session start, resume and after context compaction.

Agree on the client(s), affected files and installation scope first. Compare
existing settings and back up affected files. Complete the approved stage without
asking again for every command. Preserve unrelated instructions, hooks, native
permissions and MCP servers. This guide changes agent integration, not database
configuration or services.

## Obtain the installation files

For a local build, use the exact checkout that produced the installed binaries.
Two builds can report the same version and support different learning contracts.
For published binaries, use the corresponding release tag. If the archive
is unavailable, stop and check the release instead of installing an older skill.

```sh
set -eu
version=$(mimir --version | awk '{print $2}')
test -n "$version"
test "$(mimir-mcp --version)" = "mimir-mcp $version"
work=$(mktemp -d)
curl -fL "https://github.com/kamysh/mimir/archive/refs/tags/v$version.tar.gz" -o "$work/source.tar.gz"
tar -xzf "$work/source.tar.gz" -C "$work"
cd "$work/mimir-$version"
```

## Prerequisites

- Installed `mimir` and `mimir-mcp`, with the intended database reachable.
- The chosen client: Codex, Claude Code, or both.
- A POSIX shell for these examples; `jq` for configuration checks.
- For the combined reminder, Muninn's MCP server and skill also installed.

Reuse existing connection settings. Application/database installation is covered
by [README.md](../../README.md#installation) and [AGENTS.md](../../AGENTS.md).

## Register the MCP server

Inspect the selected client's existing `mcp list` / `mcp get mimir` output first.
For a new registration, using the default binary location:

```sh
# Codex
codex mcp add mimir -- "$HOME/.local/bin/mimir-mcp"
codex mcp get mimir

# Claude Code
claude mcp add --transport stdio --scope user mimir -- "$HOME/.local/bin/mimir-mcp"
claude mcp get mimir
```

Run only the chosen client's commands. An existing registration with the correct
path and scope needs no replacement. These start a local stdio process; registration
alone does not establish connectivity in an already-open session.
Sources: [Codex MCP](https://learn.chatgpt.com/docs/extend/mcp?surface=cli),
[Claude MCP](https://code.claude.com/docs/en/mcp).

### Codex permissions for installations and upgrades

A noninteractive Codex run can report `MCP tool call requires approval, but
approval policy is never`. In that case Codex rejected the call before it
reached Mimir. A successful server registration or a healthy judge cannot
recover an experience that the client never submitted.

On installation and upgrade, inspect `tools/list` in a fresh connection.
Mimir advertises each tool’s possible effects independently of Codex permissions.
For example, `query_intervention` only simulates a change, while `propagate_from`
saves changes. Retrieval can contact a configured embedding provider.
Recheck the tool names after upgrades so a renamed tool does not lose its override.

If you trust the registered Mimir executable and want unattended learning,
review these [Codex per-tool overrides](https://developers.openai.com/codex/config-reference/).
They apply to sessions using this configuration across projects.
`query_learning_context` and `query_relevant` can retrieve stored knowledge.
`record_experience` can create or revise persistent experiences without
another prompt. Omit its table if you want to keep the existing write policy.

On first installation or upgrade, check the executable with
`codex mcp get mimir`. Back up `$CODEX_HOME/config.toml` (normally
`~/.codex/config.toml`). Merge the following tables into that file.
Update existing entries in place to avoid duplicate TOML tables. If you
registered a different server name, replace `mimir` in the table headings.

```toml
[mcp_servers.mimir.tools.query_learning_context]
approval_mode = "approve"

[mcp_servers.mimir.tools.query_relevant]
approval_mode = "approve"

[mcp_servers.mimir.tools.record_experience]
approval_mode = "approve"
```

Leave the global approval policy, sandbox and other tools unchanged. These
permissions allow calls when the agent chooses them. They do not schedule
writes or guarantee that the agent will record an outcome.

Start a fresh Codex session under the same permissions as the intended job.
Ask for a known lesson with each lookup tool. For an authorized write test,
use a disposable Mimir database and verify that `record_experience` returns
an experience ID and revision 1 for a new observation. Check an unrelated
tool still follows its previous policy. An already running session may retain
its previous configuration. To roll back, restore only the previous values
for these three tools, remove any tables you added and start a fresh session.

## Install the shared skill and standing guidance

[skill/SKILL.md](skill/SKILL.md) is the canonical skill for both clients.
It uses project-scoped queries, evidence evaluation and
selective durable writeback. No automatic retrieval or Stop gate is assumed.

| Client | Skill location for a new setup | Global instructions |
| --- | --- | --- |
| Codex | `~/.agents/skills/mimir/SKILL.md` | `~/.codex/AGENTS.md` or configured Codex home |
| Claude Code | `~/.claude/skills/mimir/SKILL.md` | `~/.claude/CLAUDE.md` |

### Update and verify every client

Repeat this step for each installed client on every upgrade, even when its
MCP command stays the same. Check which path the client discovers. Older
Codex setups may use `~/.codex/skills/mimir/SKILL.md`. Update that file in
place when active. Avoid creating a second copy in another directory.

Run the following from the matching checkout. Set `target` to the active
path for one client at a time. Review any diff and preserve local additions
when merging. The example copies the shared skill only when no file exists.

```sh
skill=docs/claude-code-setup/skill/SKILL.md
target="$HOME/.agents/skills/mimir/SKILL.md"  # new Codex setup
# target="$HOME/.codex/skills/mimir/SKILL.md"  # existing Codex setup
# target="$HOME/.claude/skills/mimir/SKILL.md" # Claude Code
mkdir -p "$(dirname "$target")"
if test -f "$target"; then
  diff -u "$target" "$skill" || test "$?" -eq 1
else
  cp "$skill" "$target"
fi
```

For an unmodified client copy, back up the existing file outside the skills
directory, then run `cp "$skill" "$target"` and `cmp "$skill" "$target"`.
For a customized file, merge the changes and verify the example below against
the installed text.

For Mimir 5.1.0 use matching contract 5 binaries and refresh both clients
if installed. Follow the [upgrade checklist](../releases/5.1.0.md). Migration 018 separates pending input from
published revisions. Migration 019 allows the judge to reinforce an existing
procedure with a cited outcome. The watcher marks its own MCP subprocess as a judge.
Never set `MIMIR_JUDGE_SESSION` for a reporting client. This separates roles
within the configured workflow. It cannot authenticate a local process that
controls its own environment and database credentials.

1. Reconnect each client to the new MCP executable and open a fresh session.
   Confirm that its Mimir skill includes “Record an experience with learning
   contract 5”. Ask it to display the path it actually read.
2. Call `learning_capabilities` in that session. This build requires
   `contract_version` 5 and `item_accounting` true. An old process can still
   serve earlier schemas after an executable replacement.
3. On a disposable database, send the [skill example](skill/SKILL.md#record-an-experience-with-learning-contract-5)
   to `record_experience`. Check revision 1, read the assigned ID with
   `get_experience`, and correct the evidence under that ID. Expect revision 2.
4. For an authorized real incident, verify the returned UUID and revision,
   then check `get_learning_review` for that revision. The watcher only processes
   submitted incidents. An idle watcher cannot establish that capture works.
   Check [review completion](../learning-assessments.md#evidence-and-review-completion)
   before reporting what was learned.

Merge [CLAUDE.md](CLAUDE.md)'s Mimir section into the client's global instructions;
its content applies to both clients. Replace an older Mimir section rather than
appending contradictory rules. Preserve other sections.
Sources: [Codex skills](https://learn.chatgpt.com/docs/build-skills),
[Claude skills](https://code.claude.com/docs/en/skills).

## Install one purpose-focused reminder

Choose [reminders/mimir.md](reminders/mimir.md) for Mimir alone, or
[reminders/mimir-muninn.md](reminders/mimir-muninn.md) when both tools and skills
are installed. The combined wording is shared with Muninn's installation guide.
If Muninn already installed a combined reminder, reuse that hook and its text
file; do not add another one for Mimir. Installing the second tool should update
an existing single-tool reminder to the combined version.

For a new reminder, from the repository root:

```sh
REMINDER_SOURCE=docs/claude-code-setup/reminders/mimir.md
# For both tools, select this instead:
# REMINDER_SOURCE=docs/claude-code-setup/reminders/mimir-muninn.md

# Codex
mkdir -p "${CODEX_HOME:-$HOME/.codex}"
cp "$REMINDER_SOURCE" "${CODEX_HOME:-$HOME/.codex}/mimir-reminder.md"
# Claude Code
mkdir -p "$HOME/.claude"
cp "$REMINDER_SOURCE" "$HOME/.claude/mimir-reminder.md"
```

Run only the selected client's copy commands. The reminder lives independently
of the source checkout. Adapt paths for a custom client configuration directory.

### Codex

Merge the `SessionStart` entry from [codex-hooks.json](codex-hooks.json) into
`${CODEX_HOME:-$HOME/.codex}/hooks.json`. Use one representation; do not duplicate
it in inline TOML or project hooks. Review and trust the new or changed definition
through `/hooks`; Codex skips untrusted definitions. Leave trust records to the
client. The unfiltered event covers startup, resume, clear and post-compaction
context. See the [Codex hook reference](https://learn.chatgpt.com/docs/hooks).

### Claude Code

Merge the `SessionStart` entry from [settings.json](settings.json) into
`~/.claude/settings.json`. Inspect it through `/hooks` and verify in a fresh
session. The unfiltered event includes startup, resume and compaction. See the
[Claude hook reference](https://code.claude.com/docs/en/hooks#sessionstart).

Both templates only read and print a text file. They perform no query or write,
compute no ratings and impose no tool-call or consolidation gate. The reminder
asks the agent to assess retrieved information in plain language. A deliberate
choice to omit the hook does not disable Mimir; report that setup choice.

## Upgrade an enforced setup

Changing the startup message alone leaves earlier enforcement active. Within the
agreed Mimir/Muninn integration scope, remove:

- Automatic `mimir hook prompt` and `mimir hook pretooluse` registrations.
- Query-sentinel reset/creation hooks and file-access gates that depend on them.
- Project-declaration marker gates/reminders used by that automatic injection.
- Required relevance ratings and per-turn writeback/consolidation Stop gates,
  including `mimir hook stop`.
- Older Mimir/Muninn reminders replaced by the single combined reminder.

Review the installed skill and global instructions too: remove fixed query/write
quotas, compulsory disposition lines and the instruction to make every insert
`working`. Durable findings use an explicit appropriate memory type; temporary
working beliefs need deliberate resolution when used. Existing beliefs are not
modified by this configuration update.

A personal Claude Stop critic that launches a second model is separate from
Mimir retrieval. When retiring that critic is part of the approved change, remove
its registration; retain its prompt/log files for recovery. Preserve Git guards,
collaboration hooks, memory-file loading and other unrelated behavior, including
any commands sharing a hook entry with the removed logic. Never replace the
entire settings file with this reference.

Legacy hook CLI commands remain available for explicitly chosen custom workflows;
the standard installer does not wire them. Optional scheduled belief-maintenance
judges are separate from the per-turn critic and are not installed, stopped or
reconfigured by this procedure.

The [Rust learning runtime](../../runtime/README.md) provides `mimir judge`
commands in the installed `mimir` binary. This agent-integration procedure does
not configure or schedule the judge. The shared skill explains experience
capture. Start `mimir judge watch` to process pending work.

## Verify configuration, delivery and usefulness separately

1. Parse the merged JSON; compare the diff with the backup. Confirm the selected
   reminder, skill and standing guidance agree and unrelated settings survived.
2. Run the actual reminder command directly. It should emit the selected text,
   exit zero and perform no retrieval or mutation. Example for a new Claude setup:

   ```sh
   printf '%s\n' '{"hook_event_name":"SessionStart","source":"compact"}' |
     sh -c 'cat "$HOME/.claude/mimir-reminder.md"'
   ```

   For Codex use the command from `codex-hooks.json`. Supplying `source: compact`
   manually tests the command's output, not client compaction.
3. Inspect client MCP registration and reconnect or use a fresh session. Make a
   focused `query_relevant` call for known stored knowledge and evaluate the result.
   A successful `mcp list` alone does not prove the running session is connected.
4. Confirm skill discovery and actual reminder delivery on startup, resume and
   after `/compact` in a disposable conversation. Use hook diagnostics/transcript
   evidence that the text reached model context. Report unsupported or untested
   events, including automatic compaction if only manual compaction was checked.
5. Give a fresh session an approach question with a relevant stored lesson,
   without explicitly naming the tool. Observe whether the agent retrieves and
   uses the lesson appropriately. If Muninn is present, also try a code-discovery
   question with the implementation location unspecified. Distinguish reminder
   delivery from useful tool selection; forced calls check connectivity only.
   After retrieval, check that the agent gives a concise 0–5 usefulness assessment,
   a reason and a next step in plain language. A client-rendered tool preview may
   still show raw JSON; the guidance controls the agent's explanation.

Report command checks, lifecycle delivery and behavioral observations separately.
Do not claim that parsing JSON or printing the reminder proves agent adoption.
