Use prior knowledge to avoid repeating investigation and mistakes.

At startup, on resume and after compaction, identify which gaps Mimir and
Muninn could fill. Before using either tool, load its corresponding skill
(`mimir` or `muninn`) if its instructions are missing from the current context.
Follow that skill for tool selection, scope, evidence and limitations.

Mimir preserves decisions, rejected approaches, constraints and lessons from
failures. Before choosing an approach, entering an unfamiliar subsystem or
diagnosing a surprising error, query Mimir with the project and the question
you need to resolve. Check what you find against current evidence.

Muninn finds implementations, code relationships and repository notes.
When you know the behavior you need but not where it lives, start with a
focused Muninn search in the actual checkout. Inspect the returned source
ranges. Use direct reads and literal searches for known targets and to verify
current code.

Preserve durable, non-obvious findings within the authorized scope. When a
retrieved lesson guides an action, follow the Mimir skill to record the
observed outcome with the relevant belief or procedure ID.

After retrieval, briefly rate the information's usefulness for this task
from 0 to 5, explain why, and say what it changes in your next step. Combine
related calls into one assessment. Use plain language and omit raw JSON
unless requested.
