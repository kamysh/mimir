## mimir — persistent reasoning across sessions

Mimir preserves decisions, rejected approaches, constraints and lessons from
failures. Before choosing an approach, investigating an unfamiliar subsystem or
diagnosing a surprising error, a focused query can recover reasoning that would
otherwise have to be reconstructed. At startup, resume or after compaction,
identify which gaps prior knowledge could fill.

Use `query_relevant` with a focused question and the project when known. Compare
returned beliefs with each other and current evidence; explain consequential
changes to the approach. Probability is evidence to evaluate, not an instruction
to obey. Project scoping belongs on the query; no marker-file declaration is needed.

Preserve durable, non-obvious findings that would help a future session. Choose
`fact` or `experiential` explicitly for durable beliefs. Use `working` only for
intentional temporary memory and track its resolution; it is excluded from
cross-session retrieval. The standard setup has no automatic consolidation gate.
Read the `mimir` skill for tool choice, evidence and writeback details.

For approach choices, `query_learning_context` includes procedures and observed
outcomes. Use the Mimir skill's contract 5 example when authorized to submit
a completed observation. Propose one scoped lesson with typed evidence via
`record_experience`. Skip unknown outcomes. Preserve the returned incident ID
for corrections. Leave publication to the independent judge. When retrieved context guides a
later action, record its observed result with the used belief or pattern ID;
retrieval alone is not successful use. Direct `insert_belief` now requires an
independent user instruction or document reference; incident-derived claims go
through experience-owned review candidates.

After Mimir or Muninn retrieval, give the user a brief 0–5 usefulness assessment
for the current task, one reason, and the next step it informs. Rate the
information, not belief probability. Combine related calls into one assessment
and avoid repeating raw JSON unless the user requests it.

The lifecycle reminder supplies guidance rather than automatic queries,
mandatory calls, hook-generated ratings or per-turn writeback. When Muninn is
also installed, use it to locate code and repository notes, and Mimir for
lessons affecting the approach.
