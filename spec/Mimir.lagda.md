# What must Mimir achieve?

Start with [the eight application requirements](Mimir/Purpose.lagda.md).
They govern the whole service history. Every operation below
must contribute to a history satisfying `ApplicationCorrectness`. Release
evidence must also meet `Evaluation`. A successful operation alone cannot
certify either. The unit of conformance is an
[service execution](Mimir/ServiceExecution.lagda.md). Each public call
must follow its guarded request protocol and every transition must satisfy
the commit, scheduling, delivery and reservation rules. A client cannot
elect to check only the request protocol.

## How the lower-level rules establish the requirements

The old request inventory could accept a completed vector query with
no eligible owner actually scored. It could also select exactly the same
repair batch after every stored vector became unusable. See the
[comparison and rejection proofs](Mimir/PurposeEvidence.lagda.md).
The following derivations use a common service history.

1. [Commit checks](Mimir/CommitAudit.lagda.md) traverse old claims,
   procedures, sources, origins, grounds, edges and ledger versions.
   Every surviving row needs a successor. Only an independently authorized
   release excuses a missing one. Migrations have no such authority.
2. [Receipt scanning](Mimir/IndexAudit.lagda.md) partitions every eligible
   belief. An old identity does not exempt it. Consecutive backlog checks
   prevent losing a previously good row under an unchanged encoder.
3. [Acquisition](Mimir/CommitAudit.lagda.md) checks durable acknowledgements
   and the actual publication of each requested candidate. Every source,
   including historical backlog, participates in the
   [service queue](Mimir/ServiceQueue.lagda.md).
4. [Delivery](Mimir/SearchDelivery.lagda.md) checks a permutation of the
   good rows before the cutoff. [Independent grading](Mimir/Workload.lagda.md)
   counts credits against the ranked prefix for each frozen query.
5. [Repair](Mimir/Reembedding.lagda.md) rechecks the backlog, text and
   encoder before publishing replacements atomically. The queue theorem
   rules out indefinite deferral under recurring authorized opportunities.
6. [Retrieval](Mimir/RetrievalProtocol.lagda.md) now reports degraded or
   unavailable service when only some or none of the pool was scored.
   No match after ranking and no eligible knowledge remain distinct.
7. [Request accounting](Mimir/ServiceMeter.lagda.md) charges retries,
   provider delays, reads and decoding against one set of reservations.
8. [Memory accounting](Mimir/ServiceMeter.lagda.md) combines concurrent
   allocations at each change and derives peak and settled bounds.

## What does the proof depend on?

Read [everyExecution](Mimir/PublicGuarantees.lagda.md) for the universal statement and
`ServiceExecution.evaluated` for the separate workload obligation.
Follow [committed search rows](Mimir/SearchProjection.lagda.md) through
[local inference](Mimir/SharedEncoder.lagda.md) and the
[populated release trial](Mimir/SearchBudget.lagda.md).
[Stable service](Mimir/StableService.lagda.md) constructs the local checks
for arbitrary sequences of reads of a ready store. The proof of
`paraphraseServed` extracts a completed nonlexical query from any passing
evaluation.

A release still needs an independently chosen profile, feasible budgets,
frozen relevance labels, attested encoder receipts and complete measurements.
[The execution proof](Mimir/Execution.lagda.md) follows fresh and reviewed
beliefs from publication through changes in confidence to later scoring.
[Queue turns](Mimir/DispatchOrder.lagda.md) determine the wait for repairs.
[The workload checker](Mimir/Workload.lagda.md) runs the ranking algorithm
on the frozen inputs before admitting a profile. A failing case rules out
a passing replay. Every matching read must reproduce the prediction.
The proof cannot assert that
a particular model understands a paraphrase or that a provider responds
within a particular number of milliseconds. Showing that all concrete
operations supply the required evidence is the implementation correspondence
obligation. A type-check alone cannot establish that claim.

## What may Mimir do?

Start with the purpose of a request and the state it may change. The application
chooses whether to return information, seek correction, prepare a decision,
publish it or wait for evidence. Every interaction must be justified by the same
specification regardless of the entry point.

A person asks to reconsider a held review. Reading evidence and
preparing a draft are permitted. Publishing it requires a separate decision and
current authority. A button label or a model reply cannot grant that authority.

Allowing each interface to decide independently would make local
changes easier. Users would face different rules for the same operation. A single
application contract costs coordination and gives every interface the same
obligations.

## How to follow a decision

Begin with [the application contract](Mimir/ApplicationBehavior.lagda.md).
For a stalled review, use [review decisions](Mimir/ReviewDecision.lagda.md)
and [operator recovery](Mimir/OperatorRecovery.lagda.md). Interface obligations
follow from those decisions. A discrepancy is a conformance issue. Neither a
working command nor a previously deployed workaround can extend the contract.

Begin with a concrete request to change a stored lesson. Read `ApplicationBehavior`
to classify the change, `ReviewDecision` to learn who may propose it and
`ApplicationProtocol` to see which effects that decision permits. Then follow
`ReviewRecord` and `CommitProtocol` to distinguish a corrected proposal from a
repeated delivery. Starting at a command handler would leave the same question
unanswered for every other caller.

The remainder is an import graph expressed as Agda. Checking this file brings all
its dependencies into the same build. An import can catch a broken type in a
dependency. It cannot establish that a running client called it or that every
possible operation appears in the graph. Those are separate correspondence and
inventory questions.

```agda
{-# OPTIONS --safe #-}
-- Top-level re-export module.
-- Import this for access to the full Mimir spec in one open.
-- Import individual submodules for targeted access:
--   Mimir.Types     — core data types (Prob, NodeId, Belief, Pattern, …)
--   Mimir.Inference — inference engine (attenuate, decay, boost, proofs)
--   Mimir.Graph     — graph operations (edges, BFS, sort, MCP semantics)
--   Mimir.Beta      — Phase 3: beliefs as Beta(α,β) (mean monotonicity, idempotence)
--   Mimir.Session   — session-scoped project side channel for hook injection (#9)
module Mimir where

import Mimir.EncoderWindows
import Mimir.Purpose
import Mimir.StructuredLearning
open Mimir.Purpose public using (ApplicationCorrectness; Evaluation)
import Mimir.PurposeEvidence
import Mimir.StableService
import Mimir.ReleaseEvidence
import Mimir.SearchMaintenance

import Mimir.ApplicationBehavior
import Mimir.ReviewDecision
import Mimir.OperatorRecovery
import Mimir.DailyReport
import Mimir.WatchDecisions

import Mimir.QuestionAdmission
import Mimir.JudgeRevision
import Mimir.HandoffRecovery
import Mimir.ReminderHold
import Mimir.JudgeWorkflow
import Mimir.JudgeCoordination
import Mimir.JudgeCommandCoordination
import Mimir.JudgeConfiguration
import Mimir.JudgeJSON
import Mimir.JudgeBackendComposition
import Mimir.NotificationConfigurationWire
import Mimir.NotificationDelivery

import Mimir.ConfigurationProtocol
import Mimir.MigrationSchema
import Mimir.CLI
import Mimir.HookProtocol
import Mimir.ConnectionProtocol
import Mimir.ServiceStartup
import Mimir.McpRuntimeComposition
import Mimir.LearningStateWire
import Mimir.JudgeScopedTools

import Mimir.LearningPublication
import Mimir.ReviewPlan
import Mimir.ReviewJournal
import Mimir.DatabaseTransaction
import Mimir.LearningTransaction
import Mimir.LearningTransactionReceipt
import Mimir.LearningInput
import Mimir.LearningNormalization
import Mimir.ReviewTransaction
import Mimir.DatabaseAdvisoryLock
import Mimir.AssessmentSelection

import Mimir.BitLogic

import Mimir.SignedMachine

import Mimir.Effects
import Mimir.Recovery
import Mimir.CharacterRules
import Mimir.NotificationSchema
import Mimir.TextFields
import Mimir.EmailAddress
import Mimir.WhitespaceWords
import Mimir.NotificationConfig
import Mimir.Radix
import Mimir.Bits

import Mimir.Connection

open import Mimir.Types     public
open import Mimir.Inference public
open import Mimir.Graph     public
open import Mimir.Evidence  public
open import Mimir.Beta      public
open import Mimir.Session   public

open import Mimir.Learning  public

-- Namespaced contracts avoid collisions with the existing public graph laws.
import Mimir.LearningContracts
import Mimir.Judge
import Mimir.Assessment
import Mimir.SourceText
import Mimir.ToolCatalog
import Mimir.McpAnnotations
import Mimir.Password
import Mimir.ConfigurationIO
import Mimir.Validation
import Mimir.Text
import Mimir.SourceSchema
import Mimir.SourceReview
import Mimir.Binary64
import Mimir.NumericValidation
import Mimir.LearningSchema
import Mimir.CommitProtocol
import Mimir.RpcReply
import Mimir.Migrations
import Mimir.DocumentStore
import Mimir.Markdown
import Mimir.EmbeddingWorker
import Mimir.EmbeddingBatch
import Mimir.Unsigned
import Mimir.ConfigurationValues
import Mimir.ConfigurationInput
import Mimir.ConfigurationPath
import Mimir.TLS
import Mimir.Collections
import Mimir.LearningCandidates
import Mimir.ReviewSchema
import Mimir.ExperienceSchema
import Mimir.OptionalTraversal
import Mimir.ReviewResolution
import Mimir.Retention
import Mimir.LearningCorrections
import Mimir.CandidateRegistry
import Mimir.CandidateBatch
import Mimir.CandidateReview
import Mimir.CandidateReplay
import Mimir.CandidateGraph
import Mimir.CandidatePublication
import Mimir.ReviewPreparation
import Mimir.ItemOwners
import Mimir.ItemAllocation
import Mimir.ReviewObservation
import Mimir.SemanticKey
import Mimir.LearningKeys
import Mimir.RevisionBounds
import Mimir.LearningTargets
import Mimir.JsonObjects
import Mimir.StructuredValue
import Mimir.RecordDecoding
import Mimir.ReviewAdmission
import Mimir.CandidateWire
import Mimir.JudgeAcknowledgement
import Mimir.JudgeTools
import Mimir.FaultWire
import Mimir.McpErrors
import Mimir.BatchReport
import Mimir.DeferredReviews
import Mimir.PendingSelection
import Mimir.CandidateDeferral
import Mimir.NotificationIncident
import Mimir.ReadLine
import Mimir.McpEnvelope
import Mimir.McpInput
import Mimir.McpExchange
import Mimir.McpRuntime
import Mimir.MigrationFinalization
import Mimir.MigrationDriver
import Mimir.EffectRestriction
import Mimir.MigrationLedgerWrite
import Mimir.EffectExpansion
import Mimir.EffectDecomposition
import Mimir.MigrationValidation
import Mimir.ExactBytes
import Mimir.FiniteTable
import Mimir.MigrationLedger
import Mimir.MigrationRows
import Mimir.MigrationHistory
import Mimir.MigrationBootstrap
import Mimir.MigrationImport
import Mimir.MigrationImportValues
import Mimir.MigrationScriptBinding
import Mimir.MigrationRuntime
import Mimir.LearningCapabilities
import Mimir.McpToolAdvertisement
import Mimir.JudgeToolCatalogue
import Mimir.JudgeHandshake
import Mimir.McpClientWire
import Mimir.McpClientRequest
import Mimir.McpClientLine
import Mimir.McpErrorWire
import Mimir.WriteAllFlush
import Mimir.McpSendBytes
import Mimir.SourceFailure
import Mimir.JudgeStateRecords
import Mimir.JudgeConfirmationLedger
import Mimir.JudgeIncident
import Mimir.JudgeIncidentEvidence
import Mimir.UnsignedMachine
import Mimir.UUIDGroups
import Mimir.UUIDSchema
import Mimir.SerdeSequence
import Mimir.BitMaskClear
import Mimir.UnixMetadata
import Mimir.JudgeFilesystem
import Mimir.JudgeDirectory
import Mimir.EffectsComposition
import Mimir.JudgeLock
import Mimir.JudgeRead
import Mimir.UnixPath
import Mimir.UnixPathParts
import Mimir.UnixPathLaws
import Mimir.JudgeStatePath
import Mimir.UnixPathParent
import Mimir.ASCIIPath
import Mimir.JudgePersistence
import Mimir.EffectsHandling

import Mimir.EffectMap


















































import Mimir.McpClientTransport
import Mimir.McpTransportEffect





import Mimir.FloatValue
import Mimir.StandardLibrary

import Mimir.CandidateGraphUniqueness
import Mimir.ItemOwnerBatch

import Mimir.ReviewLedger

import Mimir.ReviewPreparationPublication
import Mimir.ReviewPlanning
import Mimir.AssessmentWrites
import Mimir.AssessmentHistory

import Mimir.ReviewEdges
import Mimir.ReviewRecomputeTraversal
import Mimir.ApplicationFloat
import Mimir.AssessmentScores
import Mimir.AssessmentEvaluation
import Mimir.AssessmentRead
import Mimir.ExperienceRead
import Mimir.PosteriorComputation
import Mimir.EvidenceValidity
import Mimir.LearningRecompute
import Mimir.ReviewNumericalPublication
import Mimir.LearningStore
import Mimir.ExperienceRecord
import Mimir.ReviewRecord
import Mimir.LearningOperations
import Mimir.LearningHistory
import Mimir.IndependentProvenance
import Mimir.CandidateProvenance
import Mimir.BeliefExplanation
import Mimir.LearningAssessmentQueries
import Mimir.LearningQueryProtocol

import Mimir.RetrievalRanking
import Mimir.RetrievalProtocol
import Mimir.LearningContext
import Mimir.GraphNumerics
import Mimir.GraphRecords
import Mimir.ApplicationStore
import Mimir.GraphDeletion
import Mimir.InferenceProtocol
import Mimir.GraphWrites
import Mimir.GraphPaths
import Mimir.LearningContextProtocol
import Mimir.JudgeHost
import Mimir.JudgeFinalization
import Mimir.JudgeSelection
import Mimir.JudgeRevisionPolicy
import Mimir.JudgeBatchReadback
import Mimir.DocumentPublication
import Mimir.GroundingPublication
import Mimir.DocumentLoading
import Mimir.EvidenceRead
import Mimir.DocumentQuery
import Mimir.BeliefEmbedding
import Mimir.ProjectDeletion
import Mimir.GraphReadProtocol
import Mimir.GraphMutationProtocol
import Mimir.PublicInput
import Mimir.LearningWire
import Mimir.PublicRequest
import Mimir.ApplicationProtocol
import Mimir.RetrievalProgress
import Mimir.OperationLaws
import Mimir.PublicEncoding
import Mimir.ApplicationOutput
import Mimir.McpToolExecution
import Mimir.McpApplicationComposition
import Mimir.ConfigurationSchema

import Mimir.JudgeServiceBinding

import Mimir.JudgeWorkflowComposition

import Mimir.JudgeConfigurationComposition

import Mimir.JudgeStatusProtocol
import Mimir.JudgeConversation

import Mimir.JudgeHostProtocol





import Mimir.LearningHistoryWire








import Mimir.JudgeStateOperations


import Mimir.JudgeFinalizationComposition

import Mimir.JudgeMcpLifecycle

import Mimir.JudgeBatchServiceBinding


import Mimir.JudgeHandshakeBinding




import Mimir.JudgeClientStartup







import Mimir.ServiceConnection

import Mimir.CLIServiceBinding




import Mimir.OperationalConfiguration
import Mimir.ConfigurationReport
import Mimir.OperationalLogProtocol
import Mimir.OperationalLifecycle

import Mimir.Coverage
import Mimir.OptionalLimit
import Mimir.SearchProjection
import Mimir.SharedEncoder
import Mimir.SearchBudget
import Mimir.ServiceExecution
open Mimir.ServiceExecution public using (ServiceExecution)
import Mimir.PublicGuarantees
open Mimir.PublicGuarantees public using (everyExecution)
```
