# Mimir · Full specification consistency and implementation correspondence audit

Run sections 1–5 on the current pull request head. Section 6 governs the entire task, including repairs and subsequent audits. Keep each audit read-only on its pinned tree. Make repairs in the next commit so the evidence for the original failure stays reproducible.

Audit the complete application at one pinned Git tree. Treat the literate Agda specification as authoritative. Ask two questions for every observable decision. Can two implementations obey the specification and still give a user different outcomes under the same conditions? Can the shipped implementation do anything for which the specification gives no rule? Treat either answer of yes as a critical finding unless the specification explicitly defines and justifies the permitted choice.

## 1. Freeze the subject and establish coverage independently

Record commit, tree, toolchain, feature flags, platforms, database schema, persisted formats and supported upgrade origins. Identify all production variants and state which can be exercised locally. Preserve complete logs, exit codes, commands and source hashes. Use isolated fixtures, no live writes or delivery. Keep this stage read-only for the tracked application and specification.

Build two inventories independently. Derive required behavior from every literate module, including prose, examples, imports, declarations, parameters, proofs and aggregate reachability. Derive actual behavior from all shipped entry points, Rust branches, SQL, constraints, migrations, configuration, defaults, dispatch tables, timers, workers, persistence, recovery and upgrade paths. Include implicit decisions from library defaults where they affect the application. Reconcile both inventories against each other and the existing coverage registry. Investigate every unmatched item and every exclusion. Count units by behavior, since one branch can implement several obligations and one obligation can span many branches.

## 2. Establish the space of conditions

For each operation define its input domain, initial and persisted state, environmental observations, permitted histories, external events, clock, identities, revisions, ordering, resource bounds and relevant concurrent actors. Include absent, malformed, stale and contradictory observations. Distinguish an impossible internal state from corrupt or historical input that can arrive at a boundary.

Write the guard for every outcome. For every reachable state and possible next event, show that at least one rule applies and that overlapping rules agree or have specified precedence. Prove excluded combinations unreachable from every supported start, including restart and upgrade. Record a witness for each feasible branch or a symbolic family of witnesses. Cover simultaneous faults and interacting conditions. Testing predicates independently or in pairs is insufficient.

Use universally quantified reasoning for arbitrary inputs, lengths, retries and execution histories. Use induction and invariants for cycles. For finite partitions, justify equivalence of all members for the property under examination and check every feasible combination. For concurrent histories, justify every ordering reduction by showing independence of observable effects. Record exact bounds on bounded exploration. A bounded result leaves the unrestricted claim open.

## 3. Check the specification against itself

Compare plain-language requirements, examples, executable definitions, state transitions and proofs both within and across modules. Verify that adjacent operations agree on output and input types, units, identity, scope, ownership, transaction boundaries, errors and durable effects. Follow every public operation from admission through its last observable effect, including silent failures, notifications and recovery.

For each operation establish five independent obligations over all permitted conditions.

1. **Correctness.** Each allowed outcome satisfies the intended postcondition, preserves invariants and performs only authorized effects.
2. **Completeness.** Every required case has an applicable rule, including rejection, cancellation and recovery. Required capabilities have a reachable witness.
3. **Progress.** Each nonterminal state has a justified next action or an explicit wait with a wake condition. Prove eventual completion or the specified continuing behavior under stated fairness and availability assumptions. Check deadlock, starvation, livelock and unbounded retries.
4. **Failure justification.** Each failure follows from a stated condition with the right precedence, actionable response, retained evidence and exact durable effects. Identify what the application can know when a result is lost.
5. **Recovery.** Every recoverable failure has an explicit path that preserves identity, avoids duplicate effects and ends in the specified state. Every terminal failure states what remains and what can resume work.

Challenge proofs for empty premises, unreachable constructors, circular definitions, reflexive restatements, missing fields, arbitrary callbacks, unconstrained environment records, hidden assumptions and claims stronger than the proved result. Inspect abstractions at every universe level. Require a stated contract for external observations. Keep application policy inside the specification. Do not attempt to prove language formatting, compiler correctness or platform internals.

## 4. Check the implementation in both directions

For every implementation step identify the enabling specification rule, the mapping of concrete state to modeled state and all externally visible effects. Account for internal steps that can block, fail, reorder work or leave durable changes. For every required specification branch identify the implementing path in each applicable interface and production mode. Check complete traces, including intermediate observations and effects after restart. A matching final value alone is insufficient.

Include CLI, TUI, MCP, watcher, serial and parallel judges, provider protocols, review and learning workflows, scoped and unscoped retrieval, ranking and evidence, configuration, logging, database lifecycle, outbox, digest, installation and active-session upgrades. Discover additional behavior from the inventories. Use no fixed list as a coverage ceiling.

At every external or durable boundary consider failure before the effect, partial effect, successful effect with lost acknowledgement, failure during cleanup, crash, restart, retry, duplicate delivery, cancellation and concurrent replacement. Include malformed replies, conflicting input errors, clock jumps, repeated or skipped local times, stale pins, competing workers, snapshot changes, mixed versions and storage loss. For example, combine a changed remedy with a queued reminder and restart. Verify the recipient, identity, retry budget, due time and actual delivery count.

## 5. Seek counterexamples and deliver evidence

Type-check the safe aggregate, run maintained coverage checks, and compare independently derived expected traces to observed execution. Use deterministic interleavings, injected failures, differential checks and isolated database, process and upgrade tests. In scratch copies, deliberately remove a guard, swap error priority, lose a queued job or duplicate a write. Check that the relevant verification detects each change. Explain surviving mutations. Preserve original tests and failing evidence. Do not change expectations to match the implementation.

Deliver a bidirectional matrix with one row per obligation and condition family. Include the precondition, event history, guard, expected result, prohibited effects, next state, formal locations, implementation locations, evidence, bounds, assumptions and verdict. Attach minimal counterexamples with reproduction steps, impact and earliest divergence. Report totals and every uncovered item, including unverified platforms and environmental assumptions.

Use separate verdicts for specification consistency, specification completeness and implementation correspondence. Distinguish proved, exhaustively checked within a justified finite domain, tested within bounds, contradicted and unresolved. A type-checked model alone cannot establish Rust correspondence. A passing test cannot discharge a universal claim. Report full coverage only when every reachable condition is accounted for, every exclusion is justified and every claimed universal obligation is established. Otherwise state exactly which claims remain open and why. Record every finding before beginning repairs.

## 6. Repair, publish and repeat until a full audit finds nothing

1. **Preserve the result of this pass.** Record the commit, tree, findings, regression gaps and remaining uncertainty. Give each counterexample a stable reference. Carry unresolved findings forward even when a later run cannot reproduce them. A failed or skipped required check leaves the pass incomplete.
2. **Repair every finding and regression gap.** Start with the authoritative literate Agda rule. If the rule is missing or ambiguous, explain the choice, alternatives and consequences with an example, then formalize it and prove the general obligations in the same `.lagda.md` file. If the rule already decides the case, cite it and preserve it. Align every affected implementation path. Add permanent regressions that catch the original failure or surviving mutation. Preserve earlier expectations and record any deliberate specification change separately.
3. **Verify and commit.** Regenerate and verify the PDF when the specification changes. Run the checks in section 5, formatting, workspace Clippy, unit and QA tests and isolated integration tests. Replay the counterexamples and mutations. Link each finding to its rule, repair and passing evidence. Commit the repairs and verify the exact committed tree.
4. **Publish to the existing PR branch only.** Obtain explicit approval for the repository, destination branch and exact commits before each push. Push without rewriting history. Update the PR description, verify the remote head and monitor CI on that SHA through completion. Resolve failures and verify any further commits under the same rules. Never merge, push to the base branch or deploy as part of this task.
5. **Start again at section 1.** Pin the published head and rerun the full audit across the application. Rebuild both inventories, retain the previous cases and actively seek new counterexamples beyond the repaired paths. For example, after checking individual field errors, vary request order and combine a missing revision with invalid review content. Compare the complete reply and any durable effects. Record what this pass added. A passing CI run or a successful replay alone cannot close the audit.

Stop only after a fresh, complete pass on the current PR head finds no defects or regression gaps and no earlier finding remains open. Verify that the head has not changed during the pass. If it changed, restart on the new head. Report the final SHA, CI result, audit evidence and limits of the conclusions. Do not create an empty commit or push for a clean pass. If a required decision, permission or technical blocker prevents continuation, identify the unfinished step and resume there once resolved.
