---
name: mimir
description: Use Mimir's persistent belief graph when prior decisions, lessons, errors or competing approaches could affect the work, or when a durable finding would save future investigation.
---

# Mimir

Mimir preserves reasoning across sessions: decisions, rejected approaches,
constraints and lessons learned from failures. A focused query can reveal why
an apparently reasonable solution was rejected, or how a previous session
resolved the same error. At startup, resume or after compaction, use it to fill
relevant gaps before reconstructing that reasoning from scratch.

## First explicit use

On the first explicit invocation of this skill in a session, check the
active client's SessionStart reminder. Skip setup on implicit selection.
Choose `codex` or `claude` for CLIENT.

```sh
mimir integration check --client CLIENT --json
```

- If `configured`, continue silently. If `changes_available`, explain the
  listed changes and offer to install or refresh the reminder. Only after
  approval for those changes, run
  `mimir integration install --client CLIENT --expect PLAN --json`
  with the returned `plan`, then verify with the read-only check.
  If `review_codex_hook` is true, direct the user to review it in `/hooks`.
- For a conflict, a changed plan, or an unavailable command, leave settings
  alone and report the issue briefly. Continue the task even when setup is
  pending or declined. Avoid repeated offers in the same session.

The CLI embeds the reminder templates. MCP registration, permissions and
hook trust remain separate. For an explicit removal request, preview
`mimir integration uninstall --client CLIENT --dry-run --json` and apply
the approved plan with `--expect PLAN` in place of `--dry-run`.

## Retrieve what can change the decision

Before choosing an approach, entering an unfamiliar subsystem or diagnosing
a surprising error, use `query_relevant` with a focused `context` question
and the project name when known. Useful questions concern an unfamiliar subsystem, a surprising failure,
or a choice between approaches. Scope each query directly with `project`;
no session marker or `mimir hook set-project` command is needed for MCP queries.
An unscoped query can mix projects, so inspect applicability carefully.

The result is a set of beliefs, not a synthesized answer. Compare beliefs with
each other and current source or observations. Probability and confidence help
assess evidence; a high score does not make a stale belief authoritative.
Explain a material belief's effect on the approach in ordinary language.
Refine a poor query or use another source when retrieval does not help.
When choosing an approach, use `query_learning_context` to retrieve relevant
beliefs and procedures with observed outcome counts. For causal impact questions,
inspect `explain_belief` and consider `query_intervention`: its projections are
conditional on the stored graph, not proof of causation.

## Explain retrieval to the user

After a retrieval, tell the user how useful the result was for the current task:
give a 0–5 score, one short reason, and what you will do with the information.
Use 0 when nothing usable was found and 5 when it directly resolves the question.
This is your assessment of task usefulness, not the belief's probability or
confidence. When several retrievals answer one question, a single assessment
of the combined findings is enough. Explain in plain language; do not repeat
raw JSON unless the user asks for it. For example: "Mimir usefulness: 4/5 —
this recalls an earlier decision; I'll check it against the current code."

## Choose the write that matches the evidence

Within the authorized scope, submit a completed incident that could change
a future decision through `record_experience` using contract 5 below.
When retrieved knowledge guided the action, include the belief or pattern
IDs actually used and the observed outcome. Retrieval alone proves nothing.
Leave publication to the independent judge. A separate `insert_belief` or
`insert_pattern` for the same incident would count the evidence twice.

Use `insert_belief` directly for an independently established durable constraint
or explicit decision that is not a conclusion inferred from a queued incident.
The MCP tool requires `provenance: {"basis":"user_instruction"|"document",
"reference":"..."}`. Give a specific user instruction or document location;
do not label an agent inference or incident report as an independent source.
Also supply `supporting_passage_id`, the existing indexed passage ID returned
by `query_document`. Read the passage and verify that it supports the claim;
similarity only ranks suggestions. If no supporting passage is available or
embedding preparation fails, open a user dialogue instead of storing the belief.
The belief, embedding and source link are saved together after preparation;
recording the source does not change the supplied probability.
User requirements are authoritative constraints for the task, not statistical
hypotheses for the judge to approve or disprove. If both kinds of information
arrive together, keep the requirement direct and the observed incident in its
experience; state their different provenance.

## Record an experience with learning contract 5

Call `learning_capabilities` after connecting. Require `contract_version` 5
and `item_accounting` true before submitting. If the connected server is older, report the mismatch.
Do not fall back to free text, create a standalone belief, or invent evidence.

Act as the reporter. Submit one lesson only after observing a completed
action and a result that would change a future decision. Skip routine work,
plans, unknown outcomes and claims you cannot support. State what you
expected before the action, what actually happened, why you chose it and
the conditions limiting the conclusion. Keep secrets and transcripts out.
For example, after verifying that a test filter accidentally ran zero tests,
send this shape to `record_experience` using your own observations.

```json
{
  "expected_revision": 0,
  "experience": {
    "project": "test-runner",
    "problem": "A passing CI job missed a required test",
    "conditions": ["Exact name filter", "Runner allows zero matches"],
    "decision": "Inspect the number of tests executed",
    "reasoning": "Exit status alone cannot distinguish an empty run",
    "expectation": "The selected test ran once",
    "observation": "The command exited successfully with zero tests",
    "outcome": "failure",
    "lesson": "Check the executed count before accepting a filtered run",
    "applicability": "Test runners that allow empty selections",
    "evidence": [
      {"type":"verification","property":"executed count","method":"read the run summary","expected":"1","actual":"0"}
    ]
  }
}
```

Use nonblank text, at least one condition and one distinct evidence object.
Choose the appropriate `type` and include every field in its row.

| Type | Fields |
|---|---|
| measurement | metric, value, unit, conditions |
| comparison | metric, baseline, result, unit, conditions |
| verification | property, method, expected, actual |
| failure | operation, error, diagnostic |
| user_feedback | decision, feedback |
| counterexample | claim, conditions, observation |

Use finite numbers for value, baseline and result. All other evidence fields
are strings. Compare the same workload in the same unit. Use `success` or
`failure` for the observed outcome. Include optional `belief_ids` and
`pattern_id` only for knowledge actually used. Retrieval alone proves nothing.
If an existing procedure was tried, report its exact `pattern_id` and
the observed success or failure. The judge can reinforce it without
publishing another procedure. Reuse the incident ID for corrections.

Omit the ID on creation. Keep the returned `experience.id`. For a correction
read `get_experience`, edit its `experience.proposal`, add the same `id`
inside that object and submit it as `experience` with the current positive
`expected_revision`. Retry an uncertain submission unchanged.
A receipt confirms capture only. Never call `review_experience` yourself.
The independent judge checks credibility, scope and overlap. Only an accepted
change appears in `get_learning_review` and learning queries. A rejected or
redundant proposal disappears. Never resubmit it to force a lesson.

## Preserve findings that will save future work

Record a concise, project-scoped belief directly only when it is independent
of a queued experience and would change future work. Include the lesson, its
rationale and limits. Good candidates include an explicit durable decision or
an independently verified constraint. Capture failed approaches, successes and
corrections as experiences so their interpretation can be revised. Avoid secrets,
task logs, duplicated instructions and obvious facts readily available in source.

Choose `memory_type` explicitly in `insert_belief`: `fact` for declarative
knowledge, `experiential` for a corrected approach or lesson. Calibrate
`probability` and `confidence` to the evidence. Use `insert_pattern` for a reusable
situation/approach pair when that representation fits.

`working` beliefs are temporary and excluded from cross-session retrieval. They
are not the default writing strategy in this guidance. If a task needs one,
track its ID and deliberately promote or discard it when resolved. The standard
installation has no Stop gate or automatic judge to do this for the agent.

When evidence confirms or supersedes a stored claim, use support/defeat links
where the relationship is justified. A belief that is irrelevant to this task
has not thereby been disproved. Conflicting results need investigation before
choosing which claim to update. Consult the available tool schemas for argument
names; do not invent links to satisfy a writeback ritual.

## Relationship to Muninn and reminders

If Muninn is installed, use it to find relevant implementations and repository
notes; use Mimir to recover reasoning that can change the approach. Read Muninn's
skill for checkout selection and note scoping.

The startup reminder explains this purpose. It does not run retrieval or enforce
calls, hook-generated ratings, per-turn writes or a fixed exploration threshold. Use the tools
because the information can improve the work, and judge what they return.
