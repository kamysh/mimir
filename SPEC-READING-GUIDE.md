# Reading the Mimir specification

Start with [what Mimir may do](spec/Mimir.lagda.md). The application defines
the decisions and allowed effects. A command, screen, worker or remote call
must realize a permitted decision. An observed implementation behavior cannot
authorize itself.

## From purpose to execution

Begin with [the eight requirements](spec/Mimir/Purpose.lagda.md) and
[what the existing rules establish](spec/Mimir/PurposeEvidence.lagda.md).
Follow a belief through [an execution](spec/Mimir/Execution.lagda.md),
[the permitted service histories](spec/Mimir/ServiceExecution.lagda.md)
and [the guarantees visible to callers](spec/Mimir/PublicGuarantees.lagda.md).

- **Search cost and quality.** Start with [the compact search rows](spec/Mimir/SearchProjection.lagda.md)
  to see why edits preserve ranking and when validation can be reused.
  Follow [the shared encoder](spec/Mimir/SharedEncoder.lagda.md) from a
  cold request to idle expiry. Check [the release trial](spec/Mimir/SearchBudget.lagda.md)
  for the required coverage, latency and simultaneous memory measurements.
- **Preservation and acquisition.** Follow [durable writes](spec/Mimir/Journal.lagda.md),
  [the commit audit](spec/Mimir/CommitAudit.lagda.md) and
  [observations of the live store](spec/Mimir/LiveStore.lagda.md).
- **Coverage and recovery.** Check [how long inputs are divided](spec/Mimir/EncoderWindows.lagda.md),
  [which vectors need repair](spec/Mimir/IndexAudit.lagda.md),
  [when repairs run](spec/Mimir/SearchMaintenance.lagda.md),
  [dispatch order](spec/Mimir/DispatchOrder.lagda.md) and
  [progress across restarts](spec/Mimir/ServiceQueue.lagda.md).
- **Search.** Trace [how an answer is assembled](spec/Mimir/ReadProgram.lagda.md),
  [which identities ranking preserves](spec/Mimir/RankingIntegrity.lagda.md)
  and [when the answer is complete](spec/Mimir/SearchDelivery.lagda.md).
- **Evaluation.** Select [the workload](spec/Mimir/Workload.lagda.md) before
  measuring [request costs](spec/Mimir/ServiceMeter.lagda.md) against
  [the allowance](spec/Mimir/Allowance.lagda.md). Compare
  [sustained service](spec/Mimir/StableService.lagda.md) with
  [the evidence required for release](spec/Mimir/ReleaseEvidence.lagda.md).

## Application behavior

Continue with [the application contract](spec/Mimir/ApplicationBehavior.lagda.md).
[Judging a finding](spec/Mimir/ReviewDecision.lagda.md) and
[operator recovery](spec/Mimir/OperatorRecovery.lagda.md) define the responsibilities
of Mimir, the evaluator and the person. The implementation checks below are
evidence to seek after specification. They cannot authorize behavior. The prose in each topic
explains the application behavior before the declarations that enforce it.
Follow the topic's links for the transaction and proof details.

| Topic | What it covers | Implementation checks |
| --- | --- | --- |
| [Inventory checks](spec/Mimir/Coverage.lagda.md) | Source discovery, references and completeness | Unlisted file and missing module checks |
| [MCP requests and replies](spec/Mimir/McpApplicationComposition.lagda.md) | Request admission, correction guidance, and how app results become tool replies | MCP admission and connection tests |
| [Direct belief publication](spec/Mimir/BeliefEmbedding.lagda.md) and [beliefs from reviews](spec/Mimir/ReviewBeliefPreparation.lagda.md) | Which inputs must be prepared, where the UUID comes from, and when the complete belief is saved | PostgreSQL publication and MCP review tests |
| [Weighted evidence](spec/Mimir/GroundingPublication.lagda.md) and [reading citations](spec/Mimir/EvidenceRead.lagda.md) | What changes the belief, what records a source, and how citations are selected | Evidence rollback and MCP retrieval tests |
| [Document loading](spec/Mimir/DocumentLoading.lagda.md) and [document search](spec/Mimir/DocumentQuery.lagda.md) | Atomic replacement of an index and scoped search over its passages | PostgreSQL document replacement and search tests |
| [Belief search](spec/Mimir/RetrievalProtocol.lagda.md) and [learning context](spec/Mimir/LearningContextProtocol.lagda.md) | Eligibility, ranking, result selection, and semantic-search availability | MCP retrieval and learning-context tests |
| [Experience recording](spec/Mimir/ExperienceRecord.lagda.md), [review correction](spec/Mimir/ReviewRecord.lagda.md), and [history](spec/Mimir/LearningHistory.lagda.md) | Stable identity, versioned contributions, stale requests, and consistent history | MCP correction, learning-cycle, and PostgreSQL history tests |
| [Belief explanations](spec/Mimir/BeliefExplanation.lagda.md) and [lesson assessments](spec/Mimir/AssessmentRead.lagda.md) | Current provenance and links, active contribution selection, and assessment history | MCP explanation and assessment reads in the learning cycle |
| [Inference and retirement](spec/Mimir/InferenceProtocol.lagda.md) and [project deletion](spec/Mimir/ProjectDeletion.lagda.md) | Which beliefs change or are removed, and what happens after a failed write | PostgreSQL rollback and fresh-retry tests |
| [Failed reviews](spec/Mimir/JudgeRevisionPolicy.lagda.md) | Database confirmation, fresh attempts, and actionable repair | Judge recovery specification |
| [Agent interaction](spec/Mimir/AgentInteraction.lagda.md) | Expressible instructions, distinct messages, preserved response batches, and checked adapters | Agda codec, schema and dispatcher proofs |
| [Judge watcher](spec/Mimir/JudgeHostProtocol.lagda.md) | Work selection, confirmation, deferral, outage recovery, and repair | Watcher unit tests and the isolated judge database recovery test |
| [Judge coordination](spec/Mimir/JudgeCoordination.lagda.md) | Experience ownership, finite worker capacity, correction, and uncertain publication | Coordination laws and the existing review transaction |
| [Judge command coordination](spec/Mimir/JudgeCommandCoordination.lagda.md) | Routing watch, inspection, and repair through a single owner | Ownership, handover, and worker-pool binding laws |

The [interaction audit](docs/AGENT-INTERACTION-AUDIT.md) records the checked
runtime paths, fixes and remaining recovery findings.

The [formal coverage inventory](docs/FORMAL-BEHAVIOR-COVERAGE.md) describes the
broader specification and the [external guarantees](docs/FORMAL-EXTERNAL-GUARANTEES.md)
describe assumptions about dependencies. This guide covers the reader topics
listed above. Their Agda checks establish properties of the specification
under those assumptions. Rust correspondence requires separate implementation evidence. A structural inventory check alone establishes that
the maintained operation mappings and imports exist.

Change the relevant literate decision before implementing behavior. Its prose,
example, alternatives and general formal obligations belong together. The
aggregate is [Mimir.lagda.md](spec/Mimir.lagda.md). Type-check it from
`spec/` with the repository Agda environment. The older reader and coverage
scripts still name plain Agda files. Their path migration remains separate.
Do not treat a module count or an example as proof of implementation coverage.

## Findings and conformance obligations

These are findings from the original formal sources and a static reading of
the local checkout. The checkout contains unfinished changes. A source
discrepancy here does not establish that a particular installed build executed
that path. Each link on the left is the specification that controls the
decision. The implementation evidence on the right is for later comparison.
No passing runtime check is implied.

### Gaps in the earlier specification

| Decision | What could go wrong | Obligation now expressed |
| --- | --- | --- |
| [Application authority](spec/Mimir/ApplicationBehavior.lagda.md) | Entry point inventories could show a route without saying which business data it could change. | Classify every application request. Require a guarded run and an unchanged business state for an inquiry. This is an obligation on implementations. |
| [Evaluator vocabulary](spec/Mimir/AgentInteraction.lagda.md) | The vocabulary could describe a call or an explanation but had no distinct complete assessment. | Supply the finding as a decision. Separate the automatic and preparation instructions from the historical reader. |
| [Publication](spec/Mimir/JudgeToolCatalogue.lagda.md) | Listing publication among required model tools taught the evaluator to perform Mimir’s job. | The host owns the save operation. The model never gains publication authority. |
| [Evidence access](spec/Mimir/JudgeTools.lagda.md) | The catalogue required document search but the judge had no corresponding query constructor. | Decode document search as an evidence request and check project and limit. |
| [Whole turn](spec/Mimir/ReviewDecision.lagda.md) | A valid first message could authorize action while a malformed later message remained queued. | Refuse the complete turn. A fault anywhere excludes the effectful continuation, for every initial database. |
| [Batch scope](spec/Mimir/JudgeRevision.lagda.md) | Checking only field types before dispatch could release evidence before discovering that a later request crossed a project boundary. | Check all requests first. Keep private ownership lookups separate from requested reads. Recheck live state at use. |
| [Visibility](spec/Mimir/JudgeScopedTools.lagda.md) | A missing field was converted to null. A row without a project could pass as a global belief. A second lookup could also return a different scope. | Demand explicit scope evidence on the actual result. Check observation identity as well as project before requesting history. |
| [Correction allowance](spec/Mimir/JudgeRevision.lagda.md) | Comparing error text could make a different mistake look like a new correction opportunity. | One replacement per refused turn. A successful intervening turn restores the allowance. |
| [Who answers](spec/Mimir/JudgeRevisionPolicy.lagda.md) | A request to the host could create a durable question for a person. | End the refused attempt locally. Only a genuine human obligation may open a question. |
| [Question identity](spec/Mimir/JudgeRevisionPolicy.lagda.md) | The ordinary case constructor could open a question with no question identifier. The answer rule accepted text alone. | Use a separate question record and check the displayed and current identities, source, wording and prior answers. |
| [Follow-up](spec/Mimir/JudgeRevision.lagda.md) | A queued question survived supersession of its source. | A correction retires the old queue. A confirmed review of the same source can still have a question. |
| [Transcript eligibility](spec/Mimir/JudgeBatchReadback.lagda.md) | A pending database observation alone permitted transcript publication. | Require an eligible operational failure as well. Never publish a rejected turn, provisional discussion or unattempted selection. |
| [Scheduling](spec/Mimir/WatchDecisions.lagda.md) | A pending rejected observation could monopolize immediate scans, or a durable exclusion could hide it forever. | Skip the exhausted revision for this cycle. Preserve unrelated work and require fresh eligibility after an external wake. |
| [Recovery](spec/Mimir/OperatorRecovery.lagda.md) | A retry could start without evidence that the current obligation permitted it. | Both entry points use the inspected source, the same saved answers and fresh authority. An active question blocks retry. |
| [Selection](spec/Mimir/JudgeCommandCoordination.lagda.md) | A list position could outlive the case it represented. | Inspection grants no write. Dispatch requires current selection evidence. Replacing a case withdraws the earlier choice. |
| [Session choice](spec/Mimir/Session.lagda.md) | Removal size was proved, but unique replacement and correct lookup were only comments. | A successful selection creates exactly one entry, returns the chosen project and preserves all other lookups, even from a store with duplicates. |
| [Daily report](spec/Mimir/DailyReport.lagda.md) | A configured wake alone did not define which days or counts a report covered. | Separate arrivals, corrections, judge decisions and backlog. Resume after the last confirmed day. |
| [Configuration changes](spec/Mimir/WatchDecisions.lagda.md) | The watcher could receive a change event without a rule for interpreting a replaced, missing or inaccessible file. | Rearm, distinguish observations, validate and drain on a scope change. |

### Judge review and recovery

[Lifecycle](spec/Mimir/JudgeRevisionPolicy.lagda.md#one-decision-for-a-review)
defines the decisions shared by the watcher, mail delivery, repair commands
and diagnosis. Saving an answer retires the question. A pending review remains
available for an operator to prepare and approve, even after a restart.

Change the literate specification first. Run
`nix develop --command bash scripts/formal/judge-lifecycle.sh --write`
to regenerate the Rust table. The coverage check evaluates the complete
finite domains in Agda and rejects a differing table. This checks the
decisions for each input. The [adapter](crates/cli/src/judge/lifecycle.rs)
still has to interpret stored records and apply effects correctly. The
[database recovery tests](crates/cli/tests/judge_database_recovery.rs)
exercise those boundaries with real watcher and MCP processes.

### Historical findings from the specification audit

The following table records the checkout at the time of the audit.
Use the current specification and tests to assess each finding.

| Evidence at audit time | Consequence and required behavior |
| --- | --- |
| [Case classification](crates/cli/src/judge/browser.rs) examines whether any historical event was a handoff and also searches explanatory text. | An earlier event or a quoted word can outlive the reason for the current hold. Use evidence for the outstanding obligation. Unknown evidence calls for inspection. |
| [Retry admission](crates/cli/src/judge/parallel.rs) checks case existence and later bypasses exclusions for repairs. [Retry messages](crates/cli/src/judge/mailbox.rs) carry no expected prior review or case identity. | An old selection cannot prove that the current hold still permits retry. Recheck the actual remedy and revisions at the owner. |
| [Disconnection](crates/cli/src/judge/mailbox.rs) attaches a cancellation signal to discussion. [Worker dispatch](crates/cli/src/judge/parallel.rs) obtains that signal through discussion only. | A fresh retry without a discussion lacks this cancellation path. Retire its request on departure and suppress late results. |
| [Answer update](crates/cli/src/judge/cases.rs) compares dialogue and earlier answers but omits the question identifier in its update condition. | If a withdrawn question is replaced with an identical one, an old window can satisfy those comparisons. Require the live question identity too. |
| [Correction loop](crates/cli/src/judge/runner.rs) sets the correction flag on refusal and never clears it inside the attempt. | A later turn after a successful evidence read can lose its correction. Track the turn that was refused. |
| [Admission](crates/cli/src/judge/contract.rs) tests nonempty question and context, recipient and ordering. | A host task worded as a user question can meet those structural tests. Determining who can supply the missing information requires a semantic decision. The format alone cannot prove this. |
| [Argument checks](crates/cli/src/judge/contract.rs) inspect advertised types, names and required keys. | A well-typed foreign project or an out-of-range number needs the application and scope checks before dispatching a batch. |
| [Exclusions](crates/cli/src/judge/parallel.rs) persist while a revision remains pending. [Session reset](crates/cli/src/judge/recovery.rs) clears them on scope change. [Watch](crates/cli/src/judge/watcher.rs) retains the session across ordinary wakes. | A corrected provider configuration in the same scope can leave the original work excluded. Distinguish a new external cycle from an internal scan. |
| [File observation](crates/cli/src/judge/config_events.rs) reduces every failed read to the same absent value. | A permission failure followed by deletion can look unchanged. Expose the access error and monitor restoration. |
| [Daily calendar](crates/cli/src/judge/digest.rs) schedules by instant but checks eligibility by the displayed wall time. | On a repeated hour, a wake after the first scheduled instant can appear early. Check the same resolved instant in both places. |
| [Reader check](scripts/formal/check-readers.sh), [coverage check](scripts/formal/check-coverage.sh) and [QA](tools/qa/src/formal.rs) contain old source paths. | Their old invocations cannot verify this tree. Keep verification tooling unchanged during the specification stage. A previous receipt is historical. |

### Request IDs and tool calls

The client supplies a string or integer. A number and its spelling as
text identify separate exchanges. [Request admission](spec/Mimir/ApplicationProtocol.lagda.md)
and the [server exchange](spec/Mimir/McpExchange.lagda.md) use the same
[identity rule](spec/Mimir/McpEnvelope.lagda.md). The previous specification
rejected integers and allowed calls without IDs. Both errors are corrected.
[The application proof](spec/Mimir/McpApplicationComposition.lagda.md)
covers refusal before dispatch and preservation of the store. Restoring
a connection still requires a valid request ID. ID-less notifications use
a separate path. The [server](crates/mcp/src/main.rs#L1168) checks the
envelope and machine integer range. The proof starts with decoded values
and does not establish how a JSON parser classifies numeric literals.

### What remains outside the proofs

The [older inventory](docs/FORMAL-INVENTORY.json) omitted six production Rust
files and the [work notification migration](crates/core/migrations/011_review_work_events.sql).
The [migration binding](spec/Mimir/MigrationScriptBinding.lagda.md) already
includes that script. Three further Rust files absent from the inventory are
test sources. Use the decision index and the correspondence table below to
find obligations. Neither establishes that a deployed program satisfies them.

Agda checks the modeled transitions. The database server, clock, provider,
external libraries and compiled binaries are separate systems. The read-only frame, the authenticity
of observations, the classification of personal decisions, actual screen
rendering, fairness of scheduling and the association of running services
with the modeled transitions require independent evidence. A valid digest
cursor does not prove exactly-once email delivery. No implementation change
is authorized by this guide.


## Decision index

### How an observation reaches the evaluator

- [What can the evaluator cite?](spec/Mimir/ReviewEvidence.lagda.md)

The earlier inventory classified evidence formatting as outside recovery.
The choice of evidence positions and the handling of a missing source directly
affect the evaluator’s decision. Both belong to the contract.

### Independent work and reporting

- [How the watcher keeps independent work moving](spec/Mimir/WatchDecisions.lagda.md)
- [Which days and decisions belong in a daily report?](spec/Mimir/DailyReport.lagda.md)

### One meaning for an operation

- [What must every application operation provide before execution?](spec/Mimir/ApplicationProtocol.lagda.md)
- [Which records must agree after a change?](spec/Mimir/ApplicationStore.lagda.md)
- [Which outcome does the caller receive?](spec/Mimir/ApplicationOutput.lagda.md)
- [How an MCP tool call becomes an application operation](spec/Mimir/McpApplicationComposition.lagda.md)
- [How does a local request reach the shared decision?](spec/Mimir/CLIServiceBinding.lagda.md)
- [What intent does a command express?](spec/Mimir/CLI.lagda.md)
- [Which request does each public action express?](spec/Mimir/PublicRequest.lagda.md)
- [Which operations are available to an agent?](spec/Mimir/ToolCatalog.lagda.md)
- [Which checks justify a successful reply?](spec/Mimir/McpToolExecution.lagda.md)

### Where an operation becomes visible

- [What can an interrupted operation leave behind?](spec/Mimir/Recovery.lagda.md)
- [Can every registered operation finish for the right reason?](spec/Mimir/OperationLaws.lagda.md)
- [What must the caller learn after a commit?](spec/Mimir/CommitProtocol.lagda.md)
- [What does the database promise on commit?](spec/Mimir/DatabaseTransaction.lagda.md)
- [Which operations must share a lock?](spec/Mimir/DatabaseAdvisoryLock.lagda.md)

### What a sequence of actions permits

- [Which external answer allows the next action?](spec/Mimir/Effects.lagda.md)
- [Where can a sequence be divided?](spec/Mimir/EffectDecomposition.lagda.md)
- [Which interactions replace an abstract request?](spec/Mimir/EffectExpansion.lagda.md)
- [Can formatting a result change the operation?](spec/Mimir/EffectMap.lagda.md)
- [How can a procedure stay within its permitted effects?](spec/Mimir/EffectRestriction.lagda.md)
- [What does a completed sequence establish?](spec/Mimir/EffectsComposition.lagda.md)
- [What obligations follow from delegating an operation?](spec/Mimir/EffectsHandling.lagda.md)

### How settings become active

- [Which configuration location wins?](spec/Mimir/ConfigurationPath.lagda.md)
- [Which edits are meaningful?](spec/Mimir/ConfigurationInput.lagda.md)
- [How do several changes combine?](spec/Mimir/ConfigurationValues.lagda.md)
- [Which fields make up a valid configuration?](spec/Mimir/ConfigurationSchema.lagda.md)
- [How does a settings replacement survive interruption?](spec/Mimir/ConfigurationIO.lagda.md)
- [When should an editor or a settings replacement run?](spec/Mimir/ConfigurationProtocol.lagda.md)
- [What does this configuration actually do?](spec/Mimir/ConfigurationReport.lagda.md)
- [Can the installed settings be used safely?](spec/Mimir/OperationalConfiguration.lagda.md)
- [Which settings must be checked together?](spec/Mimir/JudgeConfigurationComposition.lagda.md)

### How a session reaches the intended database

- [Which credential applies to the selected account?](spec/Mimir/Connection.lagda.md)
- [How does a connection attempt proceed and end?](spec/Mimir/ConnectionProtocol.lagda.md)
- [Which password entry applies?](spec/Mimir/Password.lagda.md)
- [What happens when the server cannot prove its identity?](spec/Mimir/TLS.lagda.md)
- [What does every database client have to establish?](spec/Mimir/ServiceConnection.lagda.md)
- [When is the application ready to serve requests?](spec/Mimir/ServiceStartup.lagda.md)

### Starting safely with existing data

- [How is the initial schema established?](spec/Mimir/MigrationBootstrap.lagda.md)
- [In which order may an upgrade proceed?](spec/Mimir/MigrationDriver.lagda.md)
- [Which outcome survives a cleanup failure?](spec/Mimir/MigrationFinalization.lagda.md)
- [Which historical migrations can be trusted?](spec/Mimir/MigrationHistory.lagda.md)
- [When may earlier migration records be imported?](spec/Mimir/MigrationImport.lagda.md)
- [How are the original migration values preserved?](spec/Mimir/MigrationImportValues.lagda.md)
- [When does recording an applied change alter history?](spec/Mimir/MigrationLedger.lagda.md)
- [What must a migration write establish?](spec/Mimir/MigrationLedgerWrite.lagda.md)
- [Which stored migration fields must decode successfully?](spec/Mimir/MigrationRows.lagda.md)
- [How are upgrade steps connected to startup?](spec/Mimir/MigrationRuntime.lagda.md)
- [Which changes does the application require?](spec/Mimir/MigrationSchema.lagda.md)
- [How does a packaged migration obtain its meaning?](spec/Mimir/MigrationScriptBinding.lagda.md)
- [What blocks a conflicting migration?](spec/Mimir/MigrationValidation.lagda.md)
- [Which migration identities and changes belong together?](spec/Mimir/Migrations.lagda.md)

### What a relationship means

- [What survives addition or removal of a belief?](spec/Mimir/Graph.lagda.md)
- [Which graph changes must succeed together?](spec/Mimir/GraphMutationProtocol.lagda.md)
- [How do direct additions change the graph?](spec/Mimir/GraphWrites.lagda.md)
- [Can a count and a page disagree?](spec/Mimir/GraphRecords.lagda.md)
- [What can a reader observe about a graph?](spec/Mimir/GraphReadProtocol.lagda.md)
- [Which relationships disappear with a node?](spec/Mimir/GraphDeletion.lagda.md)
- [Which beliefs are reachable along a path?](spec/Mimir/GraphPaths.lagda.md)
- [What keeps an existing belief eligible for evidence?](spec/Mimir/EvidenceValidity.lagda.md)

### What makes a claim traceable

- [How Mimir publishes a supported belief](spec/Mimir/BeliefEmbedding.lagda.md)
- [What counts as an independent source?](spec/Mimir/IndependentProvenance.lagda.md)
- [How a review publishes new beliefs](spec/Mimir/ReviewBeliefPreparation.lagda.md)
- [Which origin may a proposed belief claim?](spec/Mimir/CandidateProvenance.lagda.md)
- [Explaining a stored belief](spec/Mimir/BeliefExplanation.lagda.md)

### Separating a citation from its influence

- [What does the weight of a source change?](spec/Mimir/Evidence.lagda.md)
- [Reading the evidence for a belief](spec/Mimir/EvidenceRead.lagda.md)
- [How weighted evidence changes a belief](spec/Mimir/GroundingPublication.lagda.md)

### Replacing a searchable document

- [How Mimir loads and replaces a document](spec/Mimir/DocumentLoading.lagda.md)
- [What changes when one document is replaced?](spec/Mimir/DocumentPublication.lagda.md)
- [Can a passage outlive its search data?](spec/Mimir/DocumentStore.lagda.md)
- [Where does a document section begin?](spec/Mimir/Markdown.lagda.md)
- [How document search selects and ranks passages](spec/Mimir/DocumentQuery.lagda.md)

### Keeping search data attached to the right text

- [Who owns a local embedding request?](spec/Mimir/EmbeddingWorker.lagda.md)
- [Who must act on a request addressed to the host?](spec/Mimir/HandoffRecovery.lagda.md)
- [Who can answer this question?](spec/Mimir/QuestionAdmission.lagda.md)
- [Pause delivery while an operator investigates](spec/Mimir/ReminderHold.lagda.md)
- [Which prepared vector belongs to each input?](spec/Mimir/EmbeddingBatch.lagda.md)
- [How are missing search vectors restored?](spec/Mimir/Reembedding.lagda.md)

### Finding useful experience without inventing success

- [How Mimir finds relevant beliefs](spec/Mimir/RetrievalProtocol.lagda.md)
- [Why a search finishes even when the graph has cycles](spec/Mimir/RetrievalProgress.lagda.md)
- [Which matches reach the reader first?](spec/Mimir/RetrievalRanking.lagda.md)
- [What evidence accompanies a relevant lesson?](spec/Mimir/LearningContext.lagda.md)
- [How Mimir retrieves learning context](spec/Mimir/LearningContextProtocol.lagda.md)

### Reconsidering related claims

- [Inference and retirement](spec/Mimir/InferenceProtocol.lagda.md)
- [Which properties of inference hold in the ideal model?](spec/Mimir/Inference.lagda.md)
- [Which probabilities may enter a relationship?](spec/Mimir/GraphNumerics.lagda.md)
- [Which calculated belief values can be published?](spec/Mimir/PosteriorComputation.lagda.md)
- [How far must a corrected decision propagate?](spec/Mimir/ReviewRecomputeTraversal.lagda.md)
- [Which contributions survive recalculation?](spec/Mimir/LearningRecompute.lagda.md)

### Forgetting one project

- [What project deletion promises](spec/Mimir/ProjectDeletion.lagda.md)

### Recording and correcting an observation

- [How Mimir records and corrects experiences](spec/Mimir/ExperienceRecord.lagda.md)
- [Which observation and pending revision does a read return?](spec/Mimir/ExperienceRead.lagda.md)
- [One observation, one proposed lesson](spec/Mimir/StructuredLearning.lagda.md)
- [What makes an observation ready to record?](spec/Mimir/ExperienceSchema.lagda.md)
- [Which parts of an observation does the author supply?](spec/Mimir/LearningInput.lagda.md)
- [What does an observation correction have to preserve?](spec/Mimir/LearningCorrections.lagda.md)
- [How does incoming information become a stored record?](spec/Mimir/LearningNormalization.lagda.md)
- [Which operation owns a change to learning history?](spec/Mimir/LearningOperations.lagda.md)
- [What changes when a correction becomes visible?](spec/Mimir/LearningPublication.lagda.md)
- [Which learning items and citations may appear together?](spec/Mimir/LearningSchema.lagda.md)
- [Which records determine the current learning state?](spec/Mimir/LearningStore.lagda.md)
- [What must happen between locking and committing?](spec/Mimir/LearningTransaction.lagda.md)
- [What establishes that a new revision was written?](spec/Mimir/LearningTransactionReceipt.lagda.md)
- [Which inputs describe a complete learning request?](spec/Mimir/LearningWire.lagda.md)
- [How does a client interpret the current revision?](spec/Mimir/LearningStateWire.lagda.md)

### Keeping an observation attributable

- [Distinct names](spec/Mimir/SourceSchema.lagda.md)
- [Which portion of a source was selected?](spec/Mimir/SourceText.lagda.md)
- [Does the evidence contain this quotation?](spec/Mimir/SourceReview.lagda.md)
- [Who assigns the identity of a reported item?](spec/Mimir/ItemAllocation.lagda.md)
- [How can earlier history establish ownership?](spec/Mimir/ItemOwnerBackfill.lagda.md)
- [Can two items in one submission reuse an identity?](spec/Mimir/ItemOwnerBatch.lagda.md)
- [Who may refer to a statement as their own?](spec/Mimir/ItemOwners.lagda.md)
- [What happens to an earlier observation after correction?](spec/Mimir/Retention.lagda.md)

### When a proposed lesson gains an identity

- [Can a group of proposed lessons reserve identities together?](spec/Mimir/CandidateBatch.lagda.md)
- [What happens when an earlier declaration conflicts?](spec/Mimir/CandidateDeferral.lagda.md)
- [Which values must accompany a new lesson?](spec/Mimir/CandidateGraph.lagda.md)
- [Can a new lesson overwrite an unrelated one?](spec/Mimir/CandidateGraphUniqueness.lagda.md)
- [When do a lesson and its reservation become visible?](spec/Mimir/CandidatePublication.lagda.md)
- [What does a repeated local key mean?](spec/Mimir/CandidateRegistry.lagda.md)
- [How does a repeated request recover existing identities?](spec/Mimir/CandidateReplay.lagda.md)
- [How does a declaration become a concrete review target?](spec/Mimir/CandidateReview.lagda.md)
- [How does a caller distinguish claims from procedures?](spec/Mimir/CandidateWire.lagda.md)
- [May a procedure stand in for a belief?](spec/Mimir/LearningCandidates.lagda.md)
- [How do proposed lessons become actual references?](spec/Mimir/ReviewResolution.lagda.md)

### Replacing the effect of a review

- [Which review contributes to current knowledge?](spec/Mimir/Learning.lagda.md)
- [Which changes to learning records are coherent?](spec/Mimir/LearningContracts.lagda.md)
- [Which beliefs may an observation change?](spec/Mimir/LearningTargets.lagda.md)
- [Correcting a review](spec/Mimir/ReviewRecord.lagda.md)
- [What must be checked before accepting a review?](spec/Mimir/ReviewAdmission.lagda.md)
- [Which relationships belong to a review?](spec/Mimir/ReviewEdges.lagda.md)
- [How do replacement and history fit together?](spec/Mimir/ReviewJournal.lagda.md)
- [Which request produced the applied decision?](spec/Mimir/ReviewLedger.lagda.md)
- [Which belief updates must accompany a decision?](spec/Mimir/ReviewNumericalPublication.lagda.md)
- [What makes a review new, repeated or stale?](spec/Mimir/ReviewPlan.lagda.md)
- [How does a revision conflict affect the proposed change?](spec/Mimir/ReviewPlanning.lagda.md)
- [What is needed to prepare a replacement?](spec/Mimir/ReviewPreparation.lagda.md)
- [Which prepared objects become visible together?](spec/Mimir/ReviewPreparationPublication.lagda.md)
- [What makes a review structurally valid?](spec/Mimir/ReviewSchema.lagda.md)
- [How is the review committed under a lock?](spec/Mimir/ReviewTransaction.lagda.md)

### Which judgments count

- [How does an observation contribute to an assessment?](spec/Mimir/Assessment.lagda.md)
- [How is a stored assessment evaluated?](spec/Mimir/AssessmentEvaluation.lagda.md)
- [Which past judgments belong to a lesson?](spec/Mimir/AssessmentHistory.lagda.md)
- [Reading lesson assessments](spec/Mimir/AssessmentRead.lagda.md)
- [What does the displayed assessment score represent?](spec/Mimir/AssessmentScores.lagda.md)
- [Which judgments contribute to the current view?](spec/Mimir/AssessmentSelection.lagda.md)
- [What must be recorded with each new assessment?](spec/Mimir/AssessmentWrites.lagda.md)
- [Which saved assessment answers a lookup?](spec/Mimir/LearningAssessmentQueries.lagda.md)

### Reading a consistent history

- [How Mimir returns experience history](spec/Mimir/LearningHistory.lagda.md)
- [How is a previous decision returned?](spec/Mimir/LearningHistoryWire.lagda.md)
- [Which questions require a consistent read?](spec/Mimir/LearningQueryProtocol.lagda.md)

### Recognizing the same request

- [When do two learning requests mean the same thing?](spec/Mimir/LearningKeys.lagda.md)
- [How can two typed values be compared exactly?](spec/Mimir/SemanticKey.lagda.md)

### What counts as a completed review

- [Who can confirm completion?](spec/Mimir/Judge.lagda.md)
- [What evidence must accompany a batch receipt?](spec/Mimir/JudgeAcknowledgement.lagda.md)
- [How are all selected observations checked?](spec/Mimir/JudgeBatchReadback.lagda.md)
- [Do selection and confirmation refer to the same records?](spec/Mimir/JudgeBatchServiceBinding.lagda.md)
- [How does progress accumulate without counting twice?](spec/Mimir/JudgeConfirmationLedger.lagda.md)
- [What evidence allows an incident to report progress?](spec/Mimir/JudgeIncidentEvidence.lagda.md)
- [How does a reader know whether a review was saved?](spec/Mimir/ReviewObservation.lagda.md)
- [Can a batch report completion when one observation is missing?](spec/Mimir/BatchReport.lagda.md)

### How pending work makes progress

- [When should work continue, wait or stop?](spec/Mimir/JudgeHost.lagda.md)
- [How does the watcher finish one batch?](spec/Mimir/JudgeWorkflow.lagda.md)
- [How do individual receipts justify an overall result?](spec/Mimir/JudgeWorkflowComposition.lagda.md)
- [How the judge watcher completes and resumes work](spec/Mimir/JudgeHostProtocol.lagda.md)
- [How does the watcher choose eligible work?](spec/Mimir/JudgeSelection.lagda.md)
- [How much pending work may be selected?](spec/Mimir/PendingSelection.lagda.md)
- [Which holds still apply after a fresh read?](spec/Mimir/DeferredReviews.lagda.md)

### Who owns a decision while work is running

- [When may a worker act on an observation?](spec/Mimir/JudgeCoordinator.lagda.md)
- [Scheduling independent judge reviews](spec/Mimir/JudgeCoordination.lagda.md)
- [Who can admit a command during a running review?](spec/Mimir/JudgeHostCoordination.lagda.md)
- [Judge server ownership and command routing](spec/Mimir/JudgeCommandCoordination.lagda.md)

### A person controls the decision to save

- [When is a conversational proposal actionable?](spec/Mimir/JudgeConversation.lagda.md)
- [How does a person distinguish inspection, preparation and approval?](spec/Mimir/JudgeStatusProtocol.lagda.md)

### Who owes the next action

- [What can happen during one attempt?](spec/Mimir/JudgeRevision.lagda.md)
- [What happens to a failed review](spec/Mimir/JudgeRevisionPolicy.lagda.md)
- [Deciding what an experience teaches](spec/Mimir/ReviewDecision.lagda.md)
- [The agent interaction contract](spec/Mimir/AgentInteraction.lagda.md)

### What a reviewer may request

- [Who cleans up a client that cannot start?](spec/Mimir/JudgeClientStartup.lagda.md)
- [Who supervises and stops the review client?](spec/Mimir/JudgeMcpLifecycle.lagda.md)
- [How does a worker hand responsibility back?](spec/Mimir/JudgeBackendComposition.lagda.md)
- [What must a reviewer establish before requesting evidence?](spec/Mimir/JudgeHandshake.lagda.md)
- [Which connection owns a compatibility check?](spec/Mimir/JudgeHandshakeBinding.lagda.md)
- [Which capabilities must be present before work starts?](spec/Mimir/JudgeToolCatalogue.lagda.md)
- [Which questions can a reviewer ask the service?](spec/Mimir/JudgeTools.lagda.md)
- [Which evidence belongs to the selected observation?](spec/Mimir/JudgeScopedTools.lagda.md)
- [Which service operations can a reviewer reach?](spec/Mimir/JudgeServiceBinding.lagda.md)
- [Which versions of the learning contract can cooperate?](spec/Mimir/LearningCapabilities.lagda.md)
- [Which advertised operation matches a requirement?](spec/Mimir/McpToolAdvertisement.lagda.md)
- [What can an MCP tool call change?](spec/Mimir/McpAnnotations.lagda.md)

### Protecting local review state

- [Which judge settings allow a session to start?](spec/Mimir/JudgeConfiguration.lagda.md)
- [Which directories are safe for private state?](spec/Mimir/JudgeDirectory.lagda.md)
- [What must the filesystem report to the application?](spec/Mimir/JudgeFilesystem.lagda.md)
- [When does a failed owner release its lock?](spec/Mimir/JudgeLock.lagda.md)
- [Where should a session look for its state?](spec/Mimir/JudgeStatePath.lagda.md)
- [When can a local record be trusted?](spec/Mimir/JudgeRead.lagda.md)
- [When is a local report safely recorded?](spec/Mimir/JudgePersistence.lagda.md)
- [Which local records may an operation touch?](spec/Mimir/JudgeStateOperations.lagda.md)
- [Which facts belong in a report?](spec/Mimir/JudgeStateRecords.lagda.md)
- [What must survive a decoding failure?](spec/Mimir/JudgeJSON.lagda.md)

### When an incident opens and closes

- [What must be settled before reporting the batch?](spec/Mimir/JudgeFinalization.lagda.md)
- [How are local status and incident results related?](spec/Mimir/JudgeFinalizationComposition.lagda.md)
- [Which incident remains active?](spec/Mimir/JudgeIncident.lagda.md)
- [Which events belong to the same notification?](spec/Mimir/NotificationIncident.lagda.md)

### Delivering an actionable notice

- [When can an alert be delivered?](spec/Mimir/NotificationConfig.lagda.md)
- [Which delivery settings are recognized?](spec/Mimir/NotificationConfigurationWire.lagda.md)
- [When should a delivery retry or stop?](spec/Mimir/NotificationDelivery.lagda.md)
- [What must a valid notification setup contain?](spec/Mimir/NotificationSchema.lagda.md)
- [Which recipient addresses are usable?](spec/Mimir/EmailAddress.lagda.md)

### Reporting an operational problem

- [When can work continue with reduced logging?](spec/Mimir/OperationalLifecycle.lagda.md)
- [Which log entries survive a storage limit?](spec/Mimir/OperationalLogProtocol.lagda.md)
- [How is an omitted retention limit interpreted?](spec/Mimir/OptionalLimit.lagda.md)
- [What location and input explain a failure?](spec/Mimir/SourceFailure.lagda.md)

### Helping an agent in the right project

- [When may a session supply context or ask for consolidation?](spec/Mimir/HookProtocol.lagda.md)
- [How does a project choice stay with its session?](spec/Mimir/Session.lagda.md)

### Matching a request to its response

- [When has a client received a whole message?](spec/Mimir/McpClientLine.lagda.md)
- [How does a client recognize its own answer?](spec/Mimir/McpClientRequest.lagda.md)
- [What if a client loses the response stream?](spec/Mimir/McpClientTransport.lagda.md)
- [Which fields can a client rely on?](spec/Mimir/McpClientWire.lagda.md)
- [Which incoming messages require a reply?](spec/Mimir/McpEnvelope.lagda.md)
- [How does a request become a delivered result?](spec/Mimir/McpExchange.lagda.md)
- [Which input lines contain work?](spec/Mimir/McpInput.lagda.md)
- [What happens to accepted requests during shutdown?](spec/Mimir/McpRuntime.lagda.md)
- [Who must finish a request after admission?](spec/Mimir/McpRuntimeComposition.lagda.md)
- [When has the complete response been written?](spec/Mimir/McpSendBytes.lagda.md)
- [What does a transport owe its caller?](spec/Mimir/McpTransportEffect.lagda.md)
- [When does a line end without a delimiter?](spec/Mimir/ReadLine.lagda.md)
- [Which response corresponds to the pending request?](spec/Mimir/RpcReply.lagda.md)
- [What remains to send after a short write?](spec/Mimir/WriteAllFlush.lagda.md)

### Helping a caller correct a request

- [Which error details can a client recover?](spec/Mimir/McpErrorWire.lagda.md)
- [How can an agent distinguish a refusal from a fault?](spec/Mimir/McpErrors.lagda.md)
- [What information survives delivery of an error?](spec/Mimir/FaultWire.lagda.md)
- [What does a caller learn from a failed check?](spec/Mimir/Validation.lagda.md)

### Preserving meaning across representations

- [Which facts are preserved in a public response?](spec/Mimir/PublicEncoding.lagda.md)
- [How are incoming fields interpreted?](spec/Mimir/PublicInput.lagda.md)
- [Which missing or malformed field needs correction?](spec/Mimir/RecordDecoding.lagda.md)
- [How are repeated or unexpected field names handled?](spec/Mimir/JsonObjects.lagda.md)
- [How can an input keep its original shape until validation?](spec/Mimir/StructuredValue.lagda.md)
- [Which positions may be omitted in an ordered input?](spec/Mimir/SerdeSequence.lagda.md)
- [Which supplied identifiers can be parsed?](spec/Mimir/UUIDSchema.lagda.md)
- [What makes an identifier unambiguous?](spec/Mimir/UUIDGroups.lagda.md)

### Looking up a collection without losing information

- [When is a group of references complete?](spec/Mimir/Collections.lagda.md)
- [Which values change when one key is replaced?](spec/Mimir/FiniteTable.lagda.md)
- [What if one required lookup fails?](spec/Mimir/OptionalTraversal.lagda.md)

### Which text counts as supplied

- [Which characters require special treatment?](spec/Mimir/CharacterRules.lagda.md)
- [What makes a text field usable?](spec/Mimir/Text.lagda.md)
- [How are adjacent text fields separated?](spec/Mimir/TextFields.lagda.md)
- [When does a word count as a match?](spec/Mimir/WhitespaceWords.lagda.md)

### Which file an operation addresses

- [Which fixed names can be written as file paths?](spec/Mimir/ASCIIPath.lagda.md)
- [Whose file is the application about to use?](spec/Mimir/UnixMetadata.lagda.md)
- [How are file locations combined?](spec/Mimir/UnixPath.lagda.md)
- [What preserves an absolute location?](spec/Mimir/UnixPathLaws.lagda.md)
- [Which directory contains the selected file?](spec/Mimir/UnixPathParent.lagda.md)
- [How are parent components detected?](spec/Mimir/UnixPathParts.lagda.md)

### Representing identifiers and counters faithfully

- [When is a revision number exhausted?](spec/Mimir/RevisionBounds.lagda.md)
- [What happens when a signed value reaches its limit?](spec/Mimir/SignedMachine.lagda.md)
- [Which counter operations stay within bounds?](spec/Mimir/UnsignedMachine.lagda.md)
- [When can a counter be read without a sign?](spec/Mimir/Unsigned.lagda.md)
- [How is the position of a digit preserved?](spec/Mimir/Radix.lagda.md)
- [What if a stored value has the wrong length?](spec/Mimir/ExactBytes.lagda.md)
- [How many bits belong to a stored value?](spec/Mimir/Bits.lagda.md)
- [How do individual flags combine?](spec/Mimir/BitLogic.lagda.md)
- [When is a masked field empty?](spec/Mimir/BitMaskClear.lagda.md)

### What a reported confidence can mean

- [What behavior is supplied by external libraries?](spec/Mimir/StandardLibrary.lagda.md)
- [Which distinctions must a belief retain?](spec/Mimir/Types.lagda.md)
- [When may a validated number enter a calculation?](spec/Mimir/ApplicationFloat.lagda.md)
- [Which incoming numbers have a finite meaning?](spec/Mimir/Binary64.lagda.md)
- [Which numerical values can cross the boundary?](spec/Mimir/FloatValue.lagda.md)
- [Which values are acceptable at admission?](spec/Mimir/NumericValidation.lagda.md)
- [How can support change an estimate?](spec/Mimir/Beta.lagda.md)

## Correspondence table

The specification defines the decisions above. This reverse lookup identifies
the existing production artifacts that must conform to them. The table carries
forward the previous subject links and adds the omitted artifacts and new
obligations. These are review targets. A link is no assurance that every branch
has been modeled or that the implementation follows it.

| Production artifact | Relevant decisions |
| --- | --- |
| [cli/src/configuration.rs](crates/cli/src/configuration.rs) | [OperationalConfiguration](spec/Mimir/OperationalConfiguration.lagda.md), [CLI](spec/Mimir/CLI.lagda.md) |
| [cli/src/configuration/report.rs](crates/cli/src/configuration/report.rs) | [ConfigurationReport](spec/Mimir/ConfigurationReport.lagda.md) |
| [cli/src/judge/api.rs](crates/cli/src/judge/api.rs) | [JudgeBackendComposition](spec/Mimir/JudgeBackendComposition.lagda.md) |
| [cli/src/judge/attempt_control.rs](crates/cli/src/judge/attempt_control.rs) | [JudgeCoordinator](spec/Mimir/JudgeCoordinator.lagda.md) |
| [cli/src/judge/browser.rs](crates/cli/src/judge/browser.rs) | [OperatorRecovery](spec/Mimir/OperatorRecovery.lagda.md), [JudgeCommandCoordination](spec/Mimir/JudgeCommandCoordination.lagda.md) |
| [cli/src/judge/cases.rs](crates/cli/src/judge/cases.rs) | [JudgeRevisionPolicy](spec/Mimir/JudgeRevisionPolicy.lagda.md), [OperatorRecovery](spec/Mimir/OperatorRecovery.lagda.md) |
| [cli/src/judge/config.rs](crates/cli/src/judge/config.rs) | [JudgeConfiguration](spec/Mimir/JudgeConfiguration.lagda.md), [JudgeConfigurationComposition](spec/Mimir/JudgeConfigurationComposition.lagda.md), [ConfigurationSchema](spec/Mimir/ConfigurationSchema.lagda.md), [ConfigurationProtocol](spec/Mimir/ConfigurationProtocol.lagda.md) |
| [cli/src/judge/config_events.rs](crates/cli/src/judge/config_events.rs) | [WatchDecisions](spec/Mimir/WatchDecisions.lagda.md) |
| [cli/src/judge/contract.rs](crates/cli/src/judge/contract.rs) | [ReviewDecision](spec/Mimir/ReviewDecision.lagda.md), [AgentInteraction](spec/Mimir/AgentInteraction.lagda.md), [JudgeRevision](spec/Mimir/JudgeRevision.lagda.md), [JudgeScopedTools](spec/Mimir/JudgeScopedTools.lagda.md) |
| [cli/src/judge/diagnose.rs](crates/cli/src/judge/diagnose.rs) | [OperationalLifecycle](spec/Mimir/OperationalLifecycle.lagda.md), [JudgeStatusProtocol](spec/Mimir/JudgeStatusProtocol.lagda.md), [JudgeCommandCoordination](spec/Mimir/JudgeCommandCoordination.lagda.md), [OperatorRecovery](spec/Mimir/OperatorRecovery.lagda.md) |
| [cli/src/judge/digest.rs](crates/cli/src/judge/digest.rs) | [DailyReport](spec/Mimir/DailyReport.lagda.md), [NotificationDelivery](spec/Mimir/NotificationDelivery.lagda.md) |
| [cli/src/judge/evidence.rs](crates/cli/src/judge/evidence.rs) | [Evidence index](spec/Mimir/ReviewEvidence.lagda.md) |
| [cli/src/judge/harness.rs](crates/cli/src/judge/harness.rs) | [JudgeMcpLifecycle](spec/Mimir/JudgeMcpLifecycle.lagda.md), [JudgeBackendComposition](spec/Mimir/JudgeBackendComposition.lagda.md) |
| [cli/src/judge/interaction.rs](crates/cli/src/judge/interaction.rs) | [AgentInteraction](spec/Mimir/AgentInteraction.lagda.md), [JudgeRevision](spec/Mimir/JudgeRevision.lagda.md), [ReviewDecision](spec/Mimir/ReviewDecision.lagda.md) |
| [cli/src/judge/lifecycle.rs](crates/cli/src/judge/lifecycle.rs) | [JudgeRevisionPolicy](spec/Mimir/JudgeRevisionPolicy.lagda.md), [JudgeStatusProtocol](spec/Mimir/JudgeStatusProtocol.lagda.md), [JudgeCommandCoordination](spec/Mimir/JudgeCommandCoordination.lagda.md) |
| [cli/src/judge/lifecycle_table.rs](crates/cli/src/judge/lifecycle_table.rs) | [JudgeRevisionPolicy](spec/Mimir/JudgeRevisionPolicy.lagda.md) |
| [cli/src/judge/mailbox.rs](crates/cli/src/judge/mailbox.rs) | [JudgeHostCoordination](spec/Mimir/JudgeHostCoordination.lagda.md), [JudgeCommandCoordination](spec/Mimir/JudgeCommandCoordination.lagda.md), [OperatorRecovery](spec/Mimir/OperatorRecovery.lagda.md) |
| [cli/src/judge/mcp.rs](crates/cli/src/judge/mcp.rs) | [McpClientRequest](spec/Mimir/McpClientRequest.lagda.md), [McpClientTransport](spec/Mimir/McpClientTransport.lagda.md), [McpClientWire](spec/Mimir/McpClientWire.lagda.md), [JudgeClientStartup](spec/Mimir/JudgeClientStartup.lagda.md), [JudgeHandshakeBinding](spec/Mimir/JudgeHandshakeBinding.lagda.md), [JudgeMcpLifecycle](spec/Mimir/JudgeMcpLifecycle.lagda.md) |
| [cli/src/judge/mod.rs](crates/cli/src/judge/mod.rs) | [JudgeHost](spec/Mimir/JudgeHost.lagda.md), [JudgeHostProtocol](spec/Mimir/JudgeHostProtocol.lagda.md), [JudgeStatusProtocol](spec/Mimir/JudgeStatusProtocol.lagda.md) |
| [cli/src/judge/notification.rs](crates/cli/src/judge/notification.rs) | [JudgeFinalizationComposition](spec/Mimir/JudgeFinalizationComposition.lagda.md), [DailyReport](spec/Mimir/DailyReport.lagda.md), [NotificationIncident](spec/Mimir/NotificationIncident.lagda.md), [NotificationDelivery](spec/Mimir/NotificationDelivery.lagda.md) |
| [cli/src/judge/parallel.rs](crates/cli/src/judge/parallel.rs) | [JudgeHostCoordination](spec/Mimir/JudgeHostCoordination.lagda.md), [WatchDecisions](spec/Mimir/WatchDecisions.lagda.md), [JudgeCoordinator](spec/Mimir/JudgeCoordinator.lagda.md), [OperatorRecovery](spec/Mimir/OperatorRecovery.lagda.md) |
| [cli/src/judge/process.rs](crates/cli/src/judge/process.rs) | [JudgeMcpLifecycle](spec/Mimir/JudgeMcpLifecycle.lagda.md) |
| [cli/src/judge/recovery.rs](crates/cli/src/judge/recovery.rs) | [JudgeRevisionPolicy](spec/Mimir/JudgeRevisionPolicy.lagda.md), [JudgeHostProtocol](spec/Mimir/JudgeHostProtocol.lagda.md), [WatchDecisions](spec/Mimir/WatchDecisions.lagda.md) |
| [cli/src/judge/repair.rs](crates/cli/src/judge/repair.rs) | [JudgeConversation](spec/Mimir/JudgeConversation.lagda.md), [JudgeCommandCoordination](spec/Mimir/JudgeCommandCoordination.lagda.md), [JudgeHostProtocol](spec/Mimir/JudgeHostProtocol.lagda.md), [ReviewObservation](spec/Mimir/ReviewObservation.lagda.md), [OperatorRecovery](spec/Mimir/OperatorRecovery.lagda.md) |
| [cli/src/judge/repair/terminal.rs](crates/cli/src/judge/repair/terminal.rs) | [JudgeConversation](spec/Mimir/JudgeConversation.lagda.md), [JudgeCommandCoordination](spec/Mimir/JudgeCommandCoordination.lagda.md), [JudgeHostProtocol](spec/Mimir/JudgeHostProtocol.lagda.md), [ReviewObservation](spec/Mimir/ReviewObservation.lagda.md) |
| [cli/src/judge/repair/tui.rs](crates/cli/src/judge/repair/tui.rs) | [JudgeConversation](spec/Mimir/JudgeConversation.lagda.md), [JudgeCommandCoordination](spec/Mimir/JudgeCommandCoordination.lagda.md), [JudgeHostProtocol](spec/Mimir/JudgeHostProtocol.lagda.md), [ReviewObservation](spec/Mimir/ReviewObservation.lagda.md), [OperatorRecovery](spec/Mimir/OperatorRecovery.lagda.md) |
| [cli/src/judge/runner.rs](crates/cli/src/judge/runner.rs) | [JudgeWorkflow](spec/Mimir/JudgeWorkflow.lagda.md), [JudgeWorkflowComposition](spec/Mimir/JudgeWorkflowComposition.lagda.md), [JudgeRevision](spec/Mimir/JudgeRevision.lagda.md), [JudgeScopedTools](spec/Mimir/JudgeScopedTools.lagda.md), [JudgeBatchServiceBinding](spec/Mimir/JudgeBatchServiceBinding.lagda.md), [JudgeBackendComposition](spec/Mimir/JudgeBackendComposition.lagda.md), [JudgeFinalizationComposition](spec/Mimir/JudgeFinalizationComposition.lagda.md), [ReviewDecision](spec/Mimir/ReviewDecision.lagda.md) |
| [cli/src/judge/state.rs](crates/cli/src/judge/state.rs) | [JudgeStateOperations](spec/Mimir/JudgeStateOperations.lagda.md), [JudgeStatePath](spec/Mimir/JudgeStatePath.lagda.md), [JudgeFilesystem](spec/Mimir/JudgeFilesystem.lagda.md) |
| [cli/src/judge/transcript.rs](crates/cli/src/judge/transcript.rs) | [JudgeBatchReadback](spec/Mimir/JudgeBatchReadback.lagda.md), [JudgeHostProtocol](spec/Mimir/JudgeHostProtocol.lagda.md), [ReviewDecision](spec/Mimir/ReviewDecision.lagda.md) |
| [cli/src/judge/watcher.rs](crates/cli/src/judge/watcher.rs) | [WatchDecisions](spec/Mimir/WatchDecisions.lagda.md), [JudgeHostProtocol](spec/Mimir/JudgeHostProtocol.lagda.md), [JudgeHostCoordination](spec/Mimir/JudgeHostCoordination.lagda.md) |
| [cli/src/main.rs](crates/cli/src/main.rs) | [CLI](spec/Mimir/CLI.lagda.md), [CLIServiceBinding](spec/Mimir/CLIServiceBinding.lagda.md), [HookProtocol](spec/Mimir/HookProtocol.lagda.md), [ConfigurationProtocol](spec/Mimir/ConfigurationProtocol.lagda.md), [JudgeHostProtocol](spec/Mimir/JudgeHostProtocol.lagda.md), [JudgeStatusProtocol](spec/Mimir/JudgeStatusProtocol.lagda.md), [ApplicationBehavior](spec/Mimir/ApplicationBehavior.lagda.md) |
| [core/migrations/001_initial.sql](crates/core/migrations/001_initial.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationRuntime](spec/Mimir/MigrationRuntime.lagda.md) |
| [core/migrations/002_database_search_path.sql](crates/core/migrations/002_database_search_path.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationRuntime](spec/Mimir/MigrationRuntime.lagda.md) |
| [core/migrations/003_belief_embeddings.sql](crates/core/migrations/003_belief_embeddings.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationRuntime](spec/Mimir/MigrationRuntime.lagda.md) |
| [core/migrations/004_evidence_edges.sql](crates/core/migrations/004_evidence_edges.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationRuntime](spec/Mimir/MigrationRuntime.lagda.md) |
| [core/migrations/005_beta_beliefs.sql](crates/core/migrations/005_beta_beliefs.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationRuntime](spec/Mimir/MigrationRuntime.lagda.md) |
| [core/migrations/006_learning.sql](crates/core/migrations/006_learning.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationRuntime](spec/Mimir/MigrationRuntime.lagda.md) |
| [core/migrations/007_review_candidates.sql](crates/core/migrations/007_review_candidates.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationRuntime](spec/Mimir/MigrationRuntime.lagda.md) |
| [core/migrations/008_assessments.sql](crates/core/migrations/008_assessments.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationRuntime](spec/Mimir/MigrationRuntime.lagda.md) |
| [core/migrations/009_learning_item_owners.sql](crates/core/migrations/009_learning_item_owners.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationRuntime](spec/Mimir/MigrationRuntime.lagda.md) |
| [core/migrations/010_postgres_item_ids.sql](crates/core/migrations/010_postgres_item_ids.sql) | [Migrations](spec/Mimir/Migrations.lagda.md), [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [ItemOwnerBackfill](spec/Mimir/ItemOwnerBackfill.lagda.md), [MigrationRuntime](spec/Mimir/MigrationRuntime.lagda.md) |
| [core/migrations/011_review_work_events.sql](crates/core/migrations/011_review_work_events.sql) | [MigrationScriptBinding](spec/Mimir/MigrationScriptBinding.lagda.md), [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [JudgeHostProtocol](spec/Mimir/JudgeHostProtocol.lagda.md) |
| [core/migrations/012_postgres_experience_ids.sql](crates/core/migrations/012_postgres_experience_ids.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationScriptBinding](spec/Mimir/MigrationScriptBinding.lagda.md), [LearningOperations](spec/Mimir/LearningOperations.lagda.md) |
| [core/migrations/013_failed_review_transcripts.sql](crates/core/migrations/013_failed_review_transcripts.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationScriptBinding](spec/Mimir/MigrationScriptBinding.lagda.md), [JudgeBatchReadback](spec/Mimir/JudgeBatchReadback.lagda.md) |
| [core/migrations/014_review_repair_cases.sql](crates/core/migrations/014_review_repair_cases.sql) | [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md), [MigrationScriptBinding](spec/Mimir/MigrationScriptBinding.lagda.md), [JudgeRevisionPolicy](spec/Mimir/JudgeRevisionPolicy.lagda.md) |
| [core/src/assessment.rs](crates/core/src/assessment.rs) | [Assessment](spec/Mimir/Assessment.lagda.md), [AssessmentScores](spec/Mimir/AssessmentScores.lagda.md), [LearningSchema](spec/Mimir/LearningSchema.lagda.md), [LearningWire](spec/Mimir/LearningWire.lagda.md) |
| [core/src/catalogue.rs](crates/core/src/catalogue.rs) | [ApplicationBehavior](spec/Mimir/ApplicationBehavior.lagda.md), [ToolCatalog](spec/Mimir/ToolCatalog.lagda.md), [PublicRequest](spec/Mimir/PublicRequest.lagda.md) |
| [core/src/config.rs](crates/core/src/config.rs) | [ConfigurationSchema](spec/Mimir/ConfigurationSchema.lagda.md), [ConfigurationValues](spec/Mimir/ConfigurationValues.lagda.md), [ConfigurationInput](spec/Mimir/ConfigurationInput.lagda.md), [ConfigurationProtocol](spec/Mimir/ConfigurationProtocol.lagda.md), [ConfigurationIO](spec/Mimir/ConfigurationIO.lagda.md), [ConfigurationPath](spec/Mimir/ConfigurationPath.lagda.md) |
| [core/src/db.rs](crates/core/src/db.rs) | [ConnectionProtocol](spec/Mimir/ConnectionProtocol.lagda.md), [McpRuntime](spec/Mimir/McpRuntime.lagda.md), [MigrationRuntime](spec/Mimir/MigrationRuntime.lagda.md), [MigrationSchema](spec/Mimir/MigrationSchema.lagda.md) |
| [core/src/documents.rs](crates/core/src/documents.rs) | [Markdown](spec/Mimir/Markdown.lagda.md), [DocumentStore](spec/Mimir/DocumentStore.lagda.md), [DocumentLoading](spec/Mimir/DocumentLoading.lagda.md) |
| [core/src/embed.rs](crates/core/src/embed.rs) | [EmbeddingBatch](spec/Mimir/EmbeddingBatch.lagda.md) |
| [core/src/graph.rs](crates/core/src/graph.rs) | [GraphRecords](spec/Mimir/GraphRecords.lagda.md), [GraphNumerics](spec/Mimir/GraphNumerics.lagda.md), [PosteriorComputation](spec/Mimir/PosteriorComputation.lagda.md), [PublicEncoding](spec/Mimir/PublicEncoding.lagda.md), [PublicRequest](spec/Mimir/PublicRequest.lagda.md) |
| [core/src/inference.rs](crates/core/src/inference.rs) | [InferenceProtocol](spec/Mimir/InferenceProtocol.lagda.md), [GraphNumerics](spec/Mimir/GraphNumerics.lagda.md), [PosteriorComputation](spec/Mimir/PosteriorComputation.lagda.md), [GraphPaths](spec/Mimir/GraphPaths.lagda.md) |
| [core/src/json_input.rs](crates/core/src/json_input.rs) | [RecordDecoding](spec/Mimir/RecordDecoding.lagda.md), [AgentInteraction](spec/Mimir/AgentInteraction.lagda.md) |
| [core/src/judge_coordination.rs](crates/core/src/judge_coordination.rs) | [JudgeCoordination](spec/Mimir/JudgeCoordination.lagda.md), [JudgeCoordinator](spec/Mimir/JudgeCoordinator.lagda.md) |
| [core/src/learning.rs](crates/core/src/learning.rs) | [LearningOperations](spec/Mimir/LearningOperations.lagda.md), [LearningSchema](spec/Mimir/LearningSchema.lagda.md), [LearningWire](spec/Mimir/LearningWire.lagda.md), [LearningQueryProtocol](spec/Mimir/LearningQueryProtocol.lagda.md), [LearningHistoryWire](spec/Mimir/LearningHistoryWire.lagda.md), [LearningAssessmentQueries](spec/Mimir/LearningAssessmentQueries.lagda.md), [LearningContextProtocol](spec/Mimir/LearningContextProtocol.lagda.md), [LearningPublication](spec/Mimir/LearningPublication.lagda.md), [LearningInput](spec/Mimir/LearningInput.lagda.md), [LearningNormalization](spec/Mimir/LearningNormalization.lagda.md), [ItemAllocation](spec/Mimir/ItemAllocation.lagda.md) |
| [core/src/proposal.rs](crates/core/src/proposal.rs) | [StructuredLearning](spec/Mimir/StructuredLearning.lagda.md) |
| [core/src/item_review.rs](crates/core/src/item_review.rs) | [SourceSchema](spec/Mimir/SourceSchema.lagda.md), [SourceReview](spec/Mimir/SourceReview.lagda.md), [ReviewAdmission](spec/Mimir/ReviewAdmission.lagda.md) |
| [core/src/lib.rs](crates/core/src/lib.rs) | [OperationLaws](spec/Mimir/OperationLaws.lagda.md), [RetrievalProgress](spec/Mimir/RetrievalProgress.lagda.md), [ApplicationProtocol](spec/Mimir/ApplicationProtocol.lagda.md), [ApplicationStore](spec/Mimir/ApplicationStore.lagda.md), [ServiceConnection](spec/Mimir/ServiceConnection.lagda.md), [GraphMutationProtocol](spec/Mimir/GraphMutationProtocol.lagda.md), [GraphReadProtocol](spec/Mimir/GraphReadProtocol.lagda.md), [GraphDeletion](spec/Mimir/GraphDeletion.lagda.md), [ProjectDeletion](spec/Mimir/ProjectDeletion.lagda.md), [InferenceProtocol](spec/Mimir/InferenceProtocol.lagda.md), [RetrievalProtocol](spec/Mimir/RetrievalProtocol.lagda.md), [DocumentLoading](spec/Mimir/DocumentLoading.lagda.md), [DocumentQuery](spec/Mimir/DocumentQuery.lagda.md), [EvidenceRead](spec/Mimir/EvidenceRead.lagda.md), [BeliefEmbedding](spec/Mimir/BeliefEmbedding.lagda.md), [ApplicationBehavior](spec/Mimir/ApplicationBehavior.lagda.md) |
| [core/src/operations.rs](crates/core/src/operations.rs) | [OperationalConfiguration](spec/Mimir/OperationalConfiguration.lagda.md), [OperationalLogProtocol](spec/Mimir/OperationalLogProtocol.lagda.md), [OperationalLifecycle](spec/Mimir/OperationalLifecycle.lagda.md) |
| [core/src/password.rs](crates/core/src/password.rs) | [Password](spec/Mimir/Password.lagda.md), [ConnectionProtocol](spec/Mimir/ConnectionProtocol.lagda.md) |
| [core/src/store.rs](crates/core/src/store.rs) | [GraphWrites](spec/Mimir/GraphWrites.lagda.md), [GraphRecords](spec/Mimir/GraphRecords.lagda.md), [GraphPaths](spec/Mimir/GraphPaths.lagda.md), [DocumentPublication](spec/Mimir/DocumentPublication.lagda.md), [GroundingPublication](spec/Mimir/GroundingPublication.lagda.md) |
| [core/src/store/conformance.rs](crates/core/src/store/conformance.rs) | [GraphPaths](spec/Mimir/GraphPaths.lagda.md), [InferenceProtocol](spec/Mimir/InferenceProtocol.lagda.md), [LearningTransaction](spec/Mimir/LearningTransaction.lagda.md), [CandidateRegistry](spec/Mimir/CandidateRegistry.lagda.md), [DocumentLoading](spec/Mimir/DocumentLoading.lagda.md), [DocumentPublication](spec/Mimir/DocumentPublication.lagda.md), [DocumentStore](spec/Mimir/DocumentStore.lagda.md), [GraphMutationProtocol](spec/Mimir/GraphMutationProtocol.lagda.md) |
| [core/src/store/learning.rs](crates/core/src/store/learning.rs) | [LearningStore](spec/Mimir/LearningStore.lagda.md), [LearningHistoryWire](spec/Mimir/LearningHistoryWire.lagda.md), [LearningTransaction](spec/Mimir/LearningTransaction.lagda.md), [LearningTransactionReceipt](spec/Mimir/LearningTransactionReceipt.lagda.md), [ReviewPreparationPublication](spec/Mimir/ReviewPreparationPublication.lagda.md), [ReviewNumericalPublication](spec/Mimir/ReviewNumericalPublication.lagda.md), [LearningRecompute](spec/Mimir/LearningRecompute.lagda.md), [CandidateRegistry](spec/Mimir/CandidateRegistry.lagda.md), [AssessmentHistory](spec/Mimir/AssessmentHistory.lagda.md), [LearningInput](spec/Mimir/LearningInput.lagda.md), [LearningNormalization](spec/Mimir/LearningNormalization.lagda.md), [ItemAllocation](spec/Mimir/ItemAllocation.lagda.md) |
| [core/src/tls.rs](crates/core/src/tls.rs) | [TLS](spec/Mimir/TLS.lagda.md), [ConnectionProtocol](spec/Mimir/ConnectionProtocol.lagda.md) |
| [core/src/validation.rs](crates/core/src/validation.rs) | [FaultWire](spec/Mimir/FaultWire.lagda.md), [McpErrors](spec/Mimir/McpErrors.lagda.md) |
| [mcp/src/learning.rs](crates/mcp/src/learning.rs) | [LearningWire](spec/Mimir/LearningWire.lagda.md), [LearningHistoryWire](spec/Mimir/LearningHistoryWire.lagda.md), [PublicRequest](spec/Mimir/PublicRequest.lagda.md), [PublicEncoding](spec/Mimir/PublicEncoding.lagda.md), [ApplicationOutput](spec/Mimir/ApplicationOutput.lagda.md), [McpToolExecution](spec/Mimir/McpToolExecution.lagda.md), [LearningInput](spec/Mimir/LearningInput.lagda.md), [LearningNormalization](spec/Mimir/LearningNormalization.lagda.md), [ItemAllocation](spec/Mimir/ItemAllocation.lagda.md) |
| [mcp/src/main.rs](crates/mcp/src/main.rs) | [McpRuntimeComposition](spec/Mimir/McpRuntimeComposition.lagda.md), [McpApplicationComposition](spec/Mimir/McpApplicationComposition.lagda.md), [McpToolExecution](spec/Mimir/McpToolExecution.lagda.md), [PublicRequest](spec/Mimir/PublicRequest.lagda.md), [PublicEncoding](spec/Mimir/PublicEncoding.lagda.md), [ApplicationOutput](spec/Mimir/ApplicationOutput.lagda.md), [ToolCatalog](spec/Mimir/ToolCatalog.lagda.md), [ApplicationBehavior](spec/Mimir/ApplicationBehavior.lagda.md) |
| [mcp/src/protocol.rs](crates/mcp/src/protocol.rs) | [McpEnvelope](spec/Mimir/McpEnvelope.lagda.md), [McpExchange](spec/Mimir/McpExchange.lagda.md), [McpApplicationComposition](spec/Mimir/McpApplicationComposition.lagda.md), [McpRuntime](spec/Mimir/McpRuntime.lagda.md), [McpToolExecution](spec/Mimir/McpToolExecution.lagda.md) |
| [mcp/src/transport.rs](crates/mcp/src/transport.rs) | [McpRuntime](spec/Mimir/McpRuntime.lagda.md), [McpRuntimeComposition](spec/Mimir/McpRuntimeComposition.lagda.md) |
| [notifications/src/config.rs](crates/notifications/src/config.rs) | [NotificationConfig](spec/Mimir/NotificationConfig.lagda.md), [NotificationSchema](spec/Mimir/NotificationSchema.lagda.md), [NotificationConfigurationWire](spec/Mimir/NotificationConfigurationWire.lagda.md) |
| [notifications/src/lib.rs](crates/notifications/src/lib.rs) | [NotificationIncident](spec/Mimir/NotificationIncident.lagda.md), [DailyReport](spec/Mimir/DailyReport.lagda.md), [NotificationDelivery](spec/Mimir/NotificationDelivery.lagda.md) |
| [notifications/src/oauth.rs](crates/notifications/src/oauth.rs) | [NotificationDelivery](spec/Mimir/NotificationDelivery.lagda.md), [NotificationConfig](spec/Mimir/NotificationConfig.lagda.md) |
| [notifications/src/smtp.rs](crates/notifications/src/smtp.rs) | [NotificationDelivery](spec/Mimir/NotificationDelivery.lagda.md), [NotificationConfig](spec/Mimir/NotificationConfig.lagda.md) |
| [notifications/src/state.rs](crates/notifications/src/state.rs) | [NotificationDelivery](spec/Mimir/NotificationDelivery.lagda.md), [NotificationConfig](spec/Mimir/NotificationConfig.lagda.md) |
