# Learning from observed actions

## Recording and reviewing

Contract 5 separates reporting from judgment. The [shared skill](claude-code-setup/skill/SKILL.md#record-an-experience-with-learning-contract-5)
gives a complete request and all six evidence shapes. Use a matching reporter,
MCP server and watcher. Older free-text submissions fail validation.
Mimir validates structure. The configured external judge evaluates the
argument. An accurate description of a test run might still fail to support
a claim about production workloads.

## Evidence and review completion

The watcher loads the pinned proposal, compares existing project knowledge
and returns a nonblank rationale and one decision in `changes_json`. Mimir
supplies the reviewer and both revision tokens. Index evidence from zero.

| Decision | Required change |
|---|---|
| accept | One pattern with situation and approach, or one belief with a verified supporting passage |
| reinforce | Retain one cited outcome for the procedure identified by the proposal’s `pattern_id` |
| confirm | One support entry for an existing belief with positive weight |
| contradict | One defeat entry for an existing belief with positive weight |
| reject | Discard unsupported input |
| duplicate | Discard redundant evidence |

For an independent use of a known procedure, the judge sends
`{"decision":"reinforce","evidence_index":0}` when the first evidence
entry supports the result. The stored review explains the decision.
The current experience supplies exactly one success or failure. Replaying
the incident does not increment the count. A published correction replaces
the earlier result. A linked proposal cannot create a new procedure.
Use `duplicate` only for redundant evidence.

For example, a new procedure can be submitted as
`{"decision":"accept","evidence_index":0,"candidates":[{"kind":"pattern","key":"check-count","situation":"A filter can select zero tests","approach":"Verify the executed count"}]}`.
Every publication needs an in-range citation. A discard has only a decision.
The reviewer explains why in the separate rationale. No follow-up question,
unresolved item or empty review completes a proposal.

The database keeps a pending revision across outages. Only publication
changes the active review, ranking and procedure outcome counts. Check
`reviewed_revision` against the submitted revision and inspect the resulting
knowledge with `query_learning_context`. Discard deletes the pending evidence
and leaves the previous accepted version intact. A first submission that is
discarded has no remaining experience. An absent ID alone cannot explain why
an input was discarded. Identical retries while pending or accepted reuse
the current identity. After deletion no record remains to deduplicate against.

## Historical assessments

Earlier assessment rows remain readable. The following scoring rules describe those rows.

## Scores and history

For the current review of each current experience version:

```
A = 1 + sum(correctness.weight * correctness.value)
B = 1 + sum(correctness.weight * (1 - correctness.value))
C = A / (A + B)
S = sum(usefulness.weight * usefulness.value)
W = sum(usefulness.weight)
U = S / (1 + W)
```

Unresolved axes add zero. The initial scores are C=0.50 and U=0.00. These are
uncalibrated estimates. Responses include evidence masses, incident and
unresolved counts, A/B/S/W, and a conditional model spread for correctness.
Zero usefulness mass means no measured benefit, which differs from measured
neutral benefit. Neither score grants authority or proves causal benefit.

`get_lesson_assessment` requires `project`, `belief_id`, `scope`, and `rubric`.
It validates project ownership and returns the current scores. Querying a valid
lesson with no active evidence returns the prior. `lesson_assessment_history`
accepts the same keys plus `offset` and `limit` (1–100) and returns immutable
contributions, their source/review revisions, current applicability flag and a
next-page offset. `experience_history` supplies the matching source versions.
History remains inspectable after a target is removed, while current-score reads
require an existing target.

`query_learning_context` includes `assessments` for the returned beliefs, grouped
by exact applicability scope and rubric. It caps groups at 100 and explicitly
sets `assessments_truncated`. Use exact assessment/history queries for known
groups beyond that retrieval budget. This does not change similarity ranking or
silently substitute a learning score for generic belief probability.

Revising an experience immediately makes its old review contributions inactive.
Revising a review replaces its contributions atomically. Retrying an acknowledged
or ambiguously acknowledged request reuses the same IDs, expected revision and
payload. Conflicting or stale payloads fail. Historical rows remain immutable;
queries join the active revision pointers so obsolete evidence cannot contribute.
