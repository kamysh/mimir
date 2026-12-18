# How does the watcher finish one batch?

Carry the original selection through retries and final readback. When one turn is
rejected, the remaining observations must still have their own outcomes.

If one selected review fails, the batch must still account for the
other selected reviews.

Stopping at the first failure gives a quick error but leaves the
rest unaccounted for.

Keep a distinction between the order in which a batch accounts for its results and
the order in which workers run. `One` and `RevisionReceipt` give the batch a way to
account for one attempt. The scheduling rules for independent workers live in [the
coordinator](JudgeCoordinator.lagda.md). Reading a sequential script alone cannot
establish concurrent progress.

```agda
{-# OPTIONS --safe #-}
-- Whole review batch: handshake, retained deferrals, selection, each selected
-- revision's final readback, and finalization.
-- A revision effect includes its concrete scoped-tool/controller trace.
module Mimir.JudgeWorkflow where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.List using (List; []; _∷_; _++_; map; foldl; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.String using (toList)
open import Mimir.Text using (Text)
import Mimir.Effects as Effects
import Mimir.JudgeHost as Host
import Mimir.JudgeRevisionPolicy as Recovery
open import Relation.Nullary using (does)
import Mimir.JudgeHandshake as Handshake
import Mimir.JudgeSelection as Selection
import Mimir.JudgeRevision as Revision
import Mimir.JudgeBatchReadback as Readback
import Mimir.JudgeFinalization as Finalization
import Mimir.JudgeStateRecords as Records
import Mimir.ReviewObservation as Observation
import Mimir.JudgeAcknowledgement as Acknowledgement
import Mimir.PublicEncoding as Encoding
import Mimir.StandardLibrary as Conversion
import Mimir.SourceFailure as Source
import Mimir.Validation as Validation

open import Mimir.UUIDGroups using (UUID)

module R = Records.Over UUID

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- A failed client start or case save keeps previously selected jobs
-- ahead of the current pin. A completed turn goes to the tail.
returnWork : List Recovery.Entry → Recovery.Entry → List Recovery.Entry → List Recovery.Entry
returnWork earlier current later = earlier ++ (current ∷ later)

keepsPin : ∀ earlier current later →
  Data.List.drop (length earlier) (returnWork earlier current later) ≡ current ∷ later
keepsPin [] current later = refl
keepsPin (_ ∷ earlier) current later = keepsPin earlier current later

data ReadDecision : Set where
  queue : Recovery.Entry → ReadDecision
  repairRead : Text → ReadDecision

failedRead : Recovery.Entry → Text → ReadDecision
failedRead (Recovery.job selectedPin turn Recovery.prepare) _ =
  queue (Recovery.job selectedPin turn Recovery.verifySource)
failedRead (Recovery.job selectedPin turn Recovery.verifySource) detail = repairRead detail
failedRead (Recovery.job selectedPin turn (Recovery.verifyOutcome obstacle)) detail = repairRead detail

onlyPreparationRequeues : ∀ item detail other → failedRead item detail ≡ queue other →
  other ≡ Recovery.job (Recovery.Entry.selected item) (Recovery.Entry.turn item) Recovery.verifySource
onlyPreparationRequeues (Recovery.job selectedPin turn Recovery.prepare) _ _ refl = refl
onlyPreparationRequeues (Recovery.job selectedPin turn Recovery.verifySource) _ _ ()
onlyPreparationRequeues (Recovery.job selectedPin turn (Recovery.verifyOutcome _)) _ _ ()

module Run (conversion : Conversion.Contract) (format : Encoding.Formatting)
  (display : Revision.Display) (contract model : ℕ) (batchLimit : Maybe ℕ)
  (project : Maybe Text) where

  module One selected = Revision.Run conversion format display selected

  record RevisionReceipt (selected : Observation.Snapshot) (report : R.Report) : Set where
    constructor reviewed
    module T = One selected
    field outcome : T.Outcome
          events : List (Maybe T.P.Event)
          executed : T.Trace (T.start report) events (T.finished outcome)

  toolStopped : (selected : Observation.Snapshot) → List (Maybe (One.P.Event selected)) → Bool
  toolStopped selected [] = false
  toolStopped selected (just (One.stopTool , tt) ∷ rest) = true
  toolStopped selected (_ ∷ rest) = toolStopped selected rest

  data Effect : Set where
    clock : Effect
    startClient : Effect
    openRepair : Recovery.Case → Text → Effect
    selection : Selection.Effect → Effect
    revision : Handshake.Contract.Ready contract model → Observation.Snapshot → R.Report → Effect
    readback : Readback.Effect → Effect
    finalize : Finalization.Effect → Effect

  Reply : Effect → Set
  Reply clock = Maybe ℕ
  Reply (openRepair problem _) = Recovery.CaseWriteError ⊎ Recovery.Publication problem
  Reply startClient = Revision.Error ⊎ Handshake.Contract.Ready contract model
  Reply (selection effect) = Selection.Reply effect
  Reply (revision clientReady selected report) = RevisionReceipt selected report
  Reply (readback effect) = Readback.Reply effect
  Reply (finalize effect) = Finalization.Reply effect
  module P = Effects.Protocol Effect Reply
  open P using (Script; done; ask; _>>=_)

  liftSelection : ∀ {A} → Selection.E.Script A → Script A
  liftSelection (Selection.E.done value) = done value
  liftSelection (Selection.E.ask effect next) = ask (selection effect) (λ reply → liftSelection (next reply))

  liftReadback : ∀ {A} → Readback.E.Script A → Script A
  liftReadback (Readback.E.done value) = done value
  liftReadback (Readback.E.ask effect next) = ask (readback effect) (λ reply → liftReadback (next reply))

  liftFinalization : ∀ {A} → Finalization.E.Script A → Script A
  liftFinalization (Finalization.E.done value) = done value
  liftFinalization (Finalization.E.ask effect next) = ask (finalize effect) (λ reply → liftFinalization (next reply))

  finalizeWith : Bool → Host.Continuation → (report : R.Report) →
    Maybe (Acknowledgement.BatchEvidence (R.Report.selectedIds report)) → Script Host.Batch
  finalizeWith readDB next report confirmation =
    liftFinalization (Finalization.finish report confirmation) >>= λ observed → done (Host.batch observed next readDB)

  failed : Host.Remedy → R.Report → Text → Revision.Error → Script Host.Batch
  failed remedy report reason failureValue = finalizeWith false (Host.whenCorrected remedy)
    (record (R.captureSource (Revision.Error.source failureValue) report)
      { status = toList "blocked" ; blockReason = just reason
      ; failureDetail = just (Revision.Error.detail failureValue) }) nothing

  finalReads : Host.Continuation → List Observation.Pin → R.Report → Bool → Script Host.Batch
  finalReads next original report failure = liftReadback (Readback.finish original report failure
    (map (λ d → Observation.deferred (R.Deferred.identity d) (R.Deferred.revision d))
      (R.Report.deferredReviews report))) >>= λ checked →
      finalizeWith true next (Readback.Readback.observed checked) (Readback.Readback.confirmation checked)

  data Disposition : Set where
    nextReview heldForRepair : Disposition
    later : Recovery.Entry → Disposition
    shared : Host.Continuation → Disposition

  -- Saving a repair case and making its email eligible are one operation.
  -- Its repair command addresses this pin. A failure to save that case
  -- leaves the original source pending and enters database recovery.
  handle : Observation.Pin → Recovery.Turn → Recovery.Obstacle → Recovery.Next → Script Disposition
  handle chosen turn obstacle Recovery.finished = done nextReview
  handle chosen turn obstacle Recovery.enqueueFresh = done (later (Recovery.entry chosen Recovery.fresh))
  handle chosen turn obstacle (Recovery.onProvider (Recovery.resetAt time)) = done (shared (Host.whenProviderResets time))
  handle chosen turn obstacle (Recovery.onProvider Recovery.providerAvailable) = done (shared Host.whenProviderAvailable)
  handle chosen turn obstacle Recovery.readAgain = done (later (Recovery.job chosen turn (Recovery.verifyOutcome obstacle)))
  handle chosen turn obstacle (Recovery.correctBackend detail) = done (shared (Host.whenCorrected (Host.selectWorkingBackend detail)))
  handle chosen turn obstacle (Recovery.askOperator choice) = ask (openRepair (Recovery.repair chosen choice) (Recovery.instructions choice)) λ where
    (inj₁ (Recovery.disconnected detail)) → done (shared Host.whenDatabaseReturns)
    (inj₁ (Recovery.refused detail)) → done (shared (Host.whenCorrected (Host.restoreDatabaseSetup detail)))
    (inj₂ (Recovery.verificationNeeded _ _)) → done heldForRepair
    (inj₂ (Recovery.opened _ _ _ _ _)) → done heldForRepair
    (inj₂ (Recovery.openedQuestion _ _ _ _ _ _ _ _)) → done heldForRepair
    (inj₂ (Recovery.rescued _ _ _)) → done nextReview
    (inj₂ (Recovery.superseded _ _ _ _)) → done nextReview
    (inj₂ Recovery.removed) → done nextReview

  decide : Observation.Pin → Recovery.Turn → Recovery.Obstacle → Script Disposition
  decide chosen turn obstacle = ask (readback (Readback.getExperience chosen)) readResult
    where
    observed : Observation.Receipt chosen → Script Disposition
    observed receipt = handle chosen turn obstacle (Recovery.afterRead turn obstacle receipt)
    readResult : Readback.Reply (Readback.getExperience chosen) → Script Disposition
    readResult (inj₁ problem) = handle chosen turn obstacle Recovery.readAgain
    readResult (inj₂ nothing) = done nextReview
    readResult (inj₂ (just row)) = observed (Observation.observe chosen (just row))

  -- Capture the work ahead of the failed reviews once. New arrivals cannot
  -- postpone their fresh turns. Each turn still has its own bounded batch.
  schedule : (clientReady : Handshake.Contract.Ready contract model) → Recovery.Selection →
    List Recovery.Entry → R.Report → Script Host.Continuation
  schedule clientReady mode [] report = done Host.scan
  schedule clientReady (Recovery.runEntry _) retries@(_ ∷ _) report =
    done (Host.scheduled retries)
  schedule clientReady Recovery.scanQueue retries@(_ ∷ _) report =
    ask (selection Selection.previousDeferred) readCases
    where
    module AllReady = Selection.Select contract model nothing project clientReady
    failedPins = map (λ item → let chosen = Recovery.Entry.selected item in
      Observation.deferred (Observation.Pin.identity chosen) (Observation.Pin.sourceRevision chosen)) retries
    dispatch : AllReady.Result → Script Host.Continuation
    dispatch (AllReady.failed remedy failure) = done (Host.whenCorrected remedy)
    dispatch (AllReady.malformed fault) = done (Host.whenCorrected
      (Host.restoreToolClient (Validation.Fault.explanation fault)))
    dispatch (AllReady.selected ready) = done (Host.scheduled
      (foldl Recovery.requeue (map (λ chosen → Recovery.entry chosen Recovery.first) (AllReady.pins ready)) retries))

    readCases : Selection.Reply Selection.previousDeferred → Script Host.Continuation
    readCases (inj₁ failure) = done (Host.whenCorrected (Host.restoreDatabaseSetup (Revision.Error.detail failure)))
    readCases (inj₂ held) = liftSelection (AllReady.reconcile held failedPins) >>= dispatch

  phase : Recovery.Selection → Recovery.Turn
  phase Recovery.scanQueue = Recovery.first
  phase (Recovery.runEntry item) = Recovery.Entry.turn item

  mutual
    revisions : Handshake.Contract.Ready contract model → Recovery.Selection → List Observation.Pin →
      List Observation.Snapshot → List Recovery.Entry → R.Report → Script Host.Batch
    revisions clientReady mode original [] retries report =
      schedule clientReady mode retries report >>= λ next → finalReads next original report false
    revisions clientReady mode original (selected ∷ rest) retries report =
      ask (revision clientReady selected report) (afterRevision clientReady mode original rest selected retries report)

    afterRevision : Handshake.Contract.Ready contract model → Recovery.Selection → List Observation.Pin →
      List Observation.Snapshot → (selected : Observation.Snapshot) → List Recovery.Entry →
      (report : R.Report) → RevisionReceipt selected report → Script Host.Batch
    afterRevision clientReady mode original rest selected retries report receipt = withClient
      (toolStopped selected (RevisionReceipt.events receipt))
      where
      result = RevisionReceipt.outcome receipt
      updated = One.Outcome.report result
      chosen = Observation.pinSnapshot selected
      proceed : Handshake.Contract.Ready contract model → Disposition → Script Host.Batch
      proceed client heldForRepair = revisions client mode original rest retries (record updated
        { deferredReviews = R.Report.deferredReviews updated ++
          R.deferred (Observation.Pin.identity chosen) (Observation.Pin.sourceRevision chosen) ∷ [] })
      proceed client nextReview = revisions client mode original rest retries updated
      proceed client (later item) = revisions client mode original rest (Recovery.requeue retries item) updated
      proceed client (shared next) = finalReads next original updated true
      resume : Handshake.Contract.Ready contract model → Script Host.Batch
      resume client with One.Outcome.obstacle selected result
      ... | nothing = proceed client nextReview
      ... | just (Recovery.invalidReply _) = proceed client nextReview
      ... | just obstacle = decide chosen (phase mode) obstacle >>= proceed client
      withClient : Bool → Script Host.Batch
      withClient false = resume clientReady
      withClient true = ask startClient λ where
        (inj₁ failure) → failed (Host.restoreToolClient (Revision.Error.detail failure))
          updated (toList "mcp_restart_failed") failure
        (inj₂ client) → resume client

  selectedBatch : (clientReady : Handshake.Contract.Ready contract model) → R.Report →
    Selection.Select.Result contract model batchLimit project clientReady → Script Host.Batch
  selectedBatch clientReady report (Selection.Select.failed remedy failureValue) =
    failed remedy report (toList "mcp_or_configuration_error") failureValue
  selectedBatch clientReady report (Selection.Select.malformed failureValue) =
    failed (Host.restoreToolClient (Validation.Fault.explanation failureValue)) report (toList "mcp_or_configuration_error") (Revision.error (Validation.Fault.explanation failureValue) nothing)
  selectedBatch clientReady report (Selection.Select.selected preparedBatch) = dispatch (Select.disposition preparedBatch)
    where
    module Select = Selection.Select contract model batchLimit project clientReady
    batch = Select.Prepared.batch preparedBatch
    pins = Select.pins preparedBatch
    updated = record report
      { selectedIds = map Observation.Pin.identity pins
      ; deferredReviews = map (λ d → R.deferred (Observation.Deferred.identity d) (Observation.Deferred.revision d))
          (Select.Prepared.deferred preparedBatch) }
    dispatch : Select.Disposition → Script Host.Batch
    dispatch Select.idle = finalizeWith true Host.whenWorkArrives (record updated { status = toList "idle" }) nothing
    dispatch Select.held = finalizeWith true Host.whenWorkArrives (record updated
      { status = toList "blocked" ; blockReason = just (toList "review_deferred") }) nothing
    dispatch Select.review = revisions clientReady Recovery.scanQueue pins batch [] updated

  pinned : Handshake.Contract.Ready contract model → Recovery.Entry → R.Report → Script Host.Batch
  pinned clientReady item before = ask (selection Selection.previousDeferred) checkCase
    where
    chosen = Recovery.Entry.selected item
    chosenID = Observation.Pin.identity chosen
    -- An obsolete turn produces no batch failure and no fabricated review.
    report = record before { status = toList "idle" }
    turn = Recovery.Entry.turn item
```

Serial and parallel owners use the same read transitions below. Keep
the selected job at the head until a client has connected. If startup
fails, leave it there. Once connected, a failed initial read queues
verification of the same pin. A failed verification opens a read repair.
A successful source verification schedules preparation for another
turn so the scheduler can reconsider other work. A lost outcome reply
requires a fresh read before publication. If keeping a repair fails,
keep the job available to the owner for another check.

A selection is a promise to account for those observations. Substituting a new
pending query at the end would make completed items disappear from the very report
meant to acknowledge them. Trace `finishTurn` and `runPending` into the readback
stage with the original selection in view.

```agda
    finishTurn : Disposition → Script Host.Batch
    finishTurn heldForRepair = finalizeWith true Host.scan (record report
      { deferredReviews = R.deferred chosenID (Observation.Pin.sourceRevision chosen) ∷ []
      ; status = toList "blocked" ; blockReason = just (toList "review_requires_repair") }) nothing
    finishTurn nextReview = finalizeWith true Host.scan report nothing
    finishTurn (later queued) = finalizeWith true (Host.scheduled (queued ∷ []))
      (record report { status = toList "partial" ; selectedIds = chosenID ∷ [] }) nothing
    finishTurn (shared next) = finalizeWith true next (record report { status = toList "blocked" }) nothing
    readProblem : Text → Script Host.Batch
    readProblem detail with failedRead item detail
    ... | queue queued = finishTurn (later queued)
    ... | repairRead reason = handle chosen turn (Recovery.toolStopped reason)
        (Recovery.askOperator (Recovery.restoreReadAccess reason)) >>= finishTurn
    runPending : Observation.Snapshot → Script Host.Batch
    runPending row with Recovery.Entry.task item
    ... | Recovery.verifyOutcome obstacle = handle chosen turn obstacle (Recovery.pending turn obstacle) >>= finishTurn
    ... | Recovery.verifySource = finishTurn (later (Recovery.entry chosen turn))
    ... | Recovery.prepare = revisions clientReady (Recovery.runEntry item) (chosen ∷ []) (row ∷ []) []
        (record report { selectedIds = Observation.Pin.identity chosen ∷ [] })
    admitted : (row : Observation.Snapshot) → Observation.Receipt chosen → Script Host.Batch
    admitted row (Observation.malformed fault) = readProblem (Validation.Fault.explanation fault)
    admitted row (Observation.found _ _ (Observation.pending _ _ _)) with Selection.inScope project row ∧
      does (Observation.stillDeferred? (Observation.deferred chosenID (Observation.Pin.sourceRevision chosen)) row)
    ... | true = runPending row
    ... | false = finalizeWith true Host.scan report nothing
    admitted row _ = finalizeWith true Host.scan report nothing
    readResult : Selection.Reply (Selection.current chosenID) → Script Host.Batch
    readResult (inj₁ problem) = readProblem (Revision.Error.detail problem)
    readResult (inj₂ nothing) = finalizeWith true Host.scan report nothing
    readResult (inj₂ (just row)) = admitted row (Observation.observe chosen (just row))
    checkCase : Selection.Reply Selection.previousDeferred → Script Host.Batch
    checkCase (inj₁ problem) = failed (Host.restoreDatabaseSetup (Revision.Error.detail problem))
      report (toList "repair_cases_unavailable") problem
    checkCase (inj₂ held) with Recovery.held chosen held
    ... | true = finalizeWith true Host.scan report nothing
    ... | false = ask (selection (Selection.current chosenID)) readResult

  afterClient : Recovery.Selection → R.Report → Reply startClient → Script Host.Batch
  afterClient mode report (inj₁ failureValue) = failed (Host.restoreToolClient (Revision.Error.detail failureValue))
    report (toList "mcp_or_configuration_error") failureValue
  afterClient Recovery.scanQueue report (inj₂ clientReady) = liftSelection
    (Selection.Select.start contract model batchLimit project clientReady) >>= selectedBatch clientReady report
  afterClient (Recovery.runEntry item) report (inj₂ clientReady) = pinned clientReady item report

  start : Recovery.Selection → Script Host.Batch
  start mode = ask clock (λ observed → ask startClient
    (afterClient mode (R.newReport observed (toList "blocked"))))

  -- Every finite prefix is defined, including interruption during a provider
  -- or transport effect.
  Runs = λ mode → P.Runs (start mode)
  Prefix = λ mode → P.Prefix (start mode)
```

## Who owns work while eligibility is checked?

Rechecking a durable hold can fail after the scheduler has removed a
turn. A later database scan can rediscover an ID but cannot reconstruct
its prior review, discussion or remaining retry budget. Keep the current
turn and the untouched tail in order until the check succeeds. For
example, if A is being checked, B is awaiting admission and C already
waits for a retry, a database error must return A, B, C. A human request
has its own response channel and must not turn into an automatic retry.
A clean negative check consumes the stale turn. A positive check hands
the turn to dispatch. Rechecking a newly scanned preparation after an
error is safe because it still has to pass the same hold and pin checks.

```agda
module AdmissionQueue where
  data Decision : Set where
    unavailable ineligible eligible : Decision

  data Action : Set where
    reconnect skip dispatch : Action

  record Plan : Set where
    constructor plan
    field action : Action
          remaining : List Recovery.Entry

  decide : Decision → Recovery.Entry → List Recovery.Entry → List Recovery.Entry → Plan
  decide unavailable item pending ready = plan reconnect (item ∷ (pending ++ ready))
  decide ineligible item pending ready = plan skip (pending ++ ready)
  decide eligible item pending ready = plan dispatch (pending ++ ready)

  preserved : ∀ item pending ready →
    Plan.remaining (decide unavailable item pending ready) ≡ item ∷ (pending ++ ready)
  preserved item pending ready = refl

  onlyEligible : ∀ decision item pending ready →
    Plan.action (decide decision item pending ready) ≡ dispatch → decision ≡ eligible
  onlyEligible unavailable item pending ready ()
  onlyEligible ineligible item pending ready ()
  onlyEligible eligible item pending ready _ = refl
```

## Where does an interrupted admission return?

The ownership decision belongs at the eligibility read. Suppose A and B
are waiting for a worker and C is already waiting for a retry. If the
read for A fails, returning the database error immediately drops A and B
from the local scheduler. Rebuilding them by scanning can lose the fact
that A already used its fresh attempt. Instead, resolve the result while
the front is still owned. Only a successful read consumes that front.
A refusal skips it and an approval dispatches it. A manual request is
answered on its own channel and never joins the automatic retry queue.

`afterRead` maps the observed database result to the ownership rule.
`interruptedRead` covers the whole read boundary for arbitrary pending
and ready tails. A test that invokes only the restoration helper cannot
detect an early return at this boundary.

```agda
  afterRead : Text ⊎ Bool → Recovery.Entry → List Recovery.Entry → List Recovery.Entry → Plan
  afterRead (inj₁ _) = decide unavailable
  afterRead (inj₂ false) = decide ineligible
  afterRead (inj₂ true) = decide eligible

  interruptedRead : ∀ reason item pending ready →
    afterRead (inj₁ reason) item pending ready ≡ plan reconnect (item ∷ (pending ++ ready))
  interruptedRead reason item pending ready = refl

  dispatchNeedsApproval : ∀ reply item pending ready →
    Plan.action (afterRead reply item pending ready) ≡ dispatch → reply ≡ inj₂ true
  dispatchNeedsApproval (inj₁ _) item pending ready ()
  dispatchNeedsApproval (inj₂ false) item pending ready ()
  dispatchNeedsApproval (inj₂ true) item pending ready _ = refl
```
