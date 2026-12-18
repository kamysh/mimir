# How does a person distinguish inspection, preparation and approval?

Asking for a revised draft leaves it unsaved until the operator
approves that draft.

Saving after every discussion reduces keystrokes but mistakes
exploration for consent.

## Reading old records and interpreting fresh replies

A historical host request directs the person to prepare a draft. A new
host request is an invalid reply. After correction fails, inspect the
reason without asking the person to answer. For example, a failed retry
that asks Mimir to save again must not generate a new question. Reusing
the old recipient as an instruction would preserve compatibility at the
cost of an endless loop. Keep that recipient only for reading old cases.

## Where to look for a diagnostic

List saved database attempts newest first, breaking time ties by descending
attempt ID. Append legacy attempts in reverse file order, skipping IDs already
seen. For example, two failures of the same source produce two rows, but
copying a trace to local storage cannot double it. A single merged timeline
would imply comparable clocks. Keeping the legacy section last avoids that.
When settings or PostgreSQL are unavailable, label local results partial and
give the reason even if the list is empty. Preserve offline access and a
successful list exit so existing local readers can still inspect their files. When opening a
trace, prefer the ID the operator supplied. Otherwise use the first incident's
trace, then the last local attempt. Only a selected ID missing locally needs a
database lookup. For example, selecting A must never show a more recent B
merely because PostgreSQL became available. Reading the database first could
give a different answer during an outage. Report a broken configuration
separately from a failed connection. Runtime details are optional for the
human view. An unreadable incident invalidates both status views.

A complete empty listing tells a different story from an empty local directory while
the database is unavailable. `Listing` gives missing settings and missing database
access their own cases. The summary describes what can be displayed without claiming
that the unavailable source contained no failures.

```agda
{-# OPTIONS --safe #-}
-- Read-only judge status/diagnostics commands. Both status and incident reads
-- occur even if the first fails. Listing diagnostics avoids the incident read;
-- An explicit trace bypasses default selection.
module Mimir.JudgeStatusProtocol where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; reverse; map; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≟_)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.String using (toList)
open import Relation.Nullary using (yes; no)
open import Mimir.Text using (Text)
import Mimir.JudgeStateRecords as Records
import Mimir.Effects as Effects
import Mimir.AgentInteraction as Interaction
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

module R = Records.Over UUID

record Summary : Set where
  constructor summary
  field identity : UUID; status : Text; blockReason : Maybe Text
        startedAt : ℕ; finishedAt : Maybe ℕ; selectedIDs : List UUID

summarize : R.Trace → Summary
summarize trace = summary (R.Trace.identity trace) (R.Trace.status trace) (R.Trace.blockReason trace)
  (R.Trace.startedAt trace) (R.Trace.finishedAt trace) (R.Trace.selectedIds trace)

data Listing : Set where completeList missingSettings missingDatabase : Listing

record StoredSummary : Set where
  field attemptID experienceID : UUID
        revision : ℕ
        created : Text

data Listed : Set where
  stored : StoredSummary → Listed
  local : Summary → Listed

uniqueLocal : List UUID → List Summary → List Listed
uniqueLocal seen [] = []
uniqueLocal seen (s ∷ ss) with Mimir.UUIDGroups.member (Summary.identity s) seen
... | true = uniqueLocal seen ss
... | false = local s ∷ uniqueLocal (Summary.identity s ∷ seen) ss

open import Data.List using (_++_)

mergeAttempts : List StoredSummary → List Summary → List Listed
mergeAttempts rows legacy = map stored rows ++ uniqueLocal (map StoredSummary.attemptID rows) (reverse legacy)

storedFirst : ∀ row rows legacy →
  mergeAttempts (row ∷ rows) legacy ≡
  stored row ∷ (map stored rows ++ uniqueLocal (StoredSummary.attemptID row ∷ map StoredSummary.attemptID rows) (reverse legacy))
storedFirst row rows legacy = refl

data Output : Set where
  invalidStatePath stateUnavailable invalidConfig databaseUnavailable : Output
  snapshot : Bool → Maybe R.Report → Maybe R.Incident → Output
  attempts : Bool → Listing → List Listed → Output
  traceOutput : Bool → Maybe R.Trace → Output

data Effect : Set where
  resolve readReport readIncident readDiagnostics : Effect
  configured : Effect
  storedAttempts : Effect
  storedTrace : UUID → Effect
  stdout : Output → Effect

Reply : Effect → Set
Reply configured = Bool
Reply storedAttempts = Text ⊎ List StoredSummary
Reply (storedTrace _) = Text ⊎ Maybe R.Trace
Reply resolve = Bool
Reply readReport = Text ⊎ Maybe R.Report
Reply readIncident = Text ⊎ Maybe R.Incident
Reply readDiagnostics = Text ⊎ R.Diagnostics
Reply (stdout _) = ⊤
module P = Effects.Protocol Effect Reply
open P using (Script; done; ask)

emit : Output → ℕ → Script ℕ
emit output code = ask (stdout output) (λ _ → done code)

statusResult : Bool → Reply readReport → Reply readIncident → Script ℕ
statusResult raw (inj₂ report) (inj₂ savedIncident) = emit (snapshot raw report savedIncident) 0
statusResult _ _ _ = emit stateUnavailable 5

status : Bool → Script ℕ
status raw = ask resolve λ where
  false → emit invalidStatePath 2
  true → ask readReport (λ report → ask readIncident (statusResult raw report))

-- The presentation mode never changes which snapshot is read. These are
-- stored reports, including when the recorded watcher no longer exists.
statusModePreservesSnapshot : ∀ raw report incident →
  statusResult raw (inj₂ report) (inj₂ incident) ≡ emit (snapshot raw report incident) 0
statusModePreservesSnapshot raw report incident = refl

data RepairAction : Set where
  answer prepare approveDraft leavePending verifyBackend verifyTool inspectCase : RepairAction

-- The presented draft carries the exact submission and both revision pins.
```

The operator may inspect evidence repeatedly before saving. A preview that retained
only its display text would have to reconstruct the review at submission time.
`Draft` carries the review value through the preparation and decision stages so a
later check can refer to the same proposal.

```agda
record Draft (Review : Set) : Set where
  constructor draft
  field experience : UUID; source priorReview : ℕ; payload : Review

-- A preparation session offers only the draft operation for review-shaped
-- calls. Publication is a separate effect of human approval below.
data ReviewTool : Set where
  prepareReview publishReview : ReviewTool

data PreparationEffect (Review : Set) : Set where
  presentDraft : Draft Review → PreparationEffect Review
  refusePublication : PreparationEffect Review

prepareUsing : ∀ {Review} → ReviewTool → Draft Review → PreparationEffect Review
prepareUsing prepareReview prepared = presentDraft prepared
prepareUsing publishReview _ = refusePublication

preparationCannotPublish : ∀ {Review} (prepared : Draft Review) →
  prepareUsing publishReview prepared ≡ refusePublication
preparationCannotPublish _ = refl

data ExplanationStep : Set where
  requestDraft reportMissingDraft : ExplanationStep

explanationDuringPreparation : Bool → ExplanationStep
explanationDuringPreparation false = requestDraft
explanationDuringPreparation true = reportMissingDraft

data DraftDecision : Set where
  approve leave : DraftDecision

data DraftEffect (Review : Set) : Set where
  pending stale : DraftEffect Review
  submit : Draft Review → DraftEffect Review

```

An operator opens a draft and pauses to read the evidence. Another reviewer
can publish while that screen stays open. Leaving the screen keeps the work
pending. Approving it asks `decideDraft` to compare the experience, source
revision and prior review again. A mismatch in any one makes the draft stale.
The extra read protects the operator from approving a draft against evidence
they never saw. A matching draft advances to submission, where the store
still has to check for changes since that comparison.

```agda
decideDraft : ∀ {Review} → Draft Review → DraftDecision → UUID → ℕ → ℕ → DraftEffect Review
decideDraft _ leave _ _ _ = pending
decideDraft prepared approve experience source prior with Draft.experience prepared ≟UUID experience
... | no _ = stale
... | yes _ with Draft.source prepared ≟ source
...   | no _ = stale
...   | yes _ with Draft.priorReview prepared ≟ prior
...     | no _ = stale
...     | yes _ = submit prepared

leavingHasNoSubmission : ∀ {Review} (prepared : Draft Review) experience source prior →
  decideDraft prepared leave experience source prior ≡ pending
leavingHasNoSubmission _ _ _ _ = refl

approvalPreservesPresentedDraft : ∀ {Review} (prepared : Draft Review) experience source prior →
  decideDraft prepared approve experience source prior ≡ stale ⊎
  decideDraft prepared approve experience source prior ≡ submit prepared
approvalPreservesPresentedDraft prepared experience source prior with Draft.experience prepared ≟UUID experience
... | no _ = inj₁ refl
... | yes _ with Draft.source prepared ≟ source
...   | no _ = inj₁ refl
...   | yes _ with Draft.priorReview prepared ≟ prior
...     | no _ = inj₁ refl
...     | yes _ = inj₂ refl

changedSourceRefusesDraft : ∀ {Review} (prepared : Draft Review) experience source prior →
  Draft.source prepared ≢ source → decideDraft prepared approve experience source prior ≡ stale
changedSourceRefusesDraft prepared experience source prior changed with Draft.experience prepared ≟UUID experience
... | no _ = refl
... | yes _ with Draft.source prepared ≟ source
...   | no _ = refl
...   | yes equality = ⊥-elim (changed equality)

dialogueAction : Interaction.Audience → RepairAction
dialogueAction Interaction.user = answer
dialogueAction Interaction.host = prepare

-- This routing concerns existing records only. A new host-directed
-- request is a protocol refusal and cannot enter the question list.
answerRequiresUser : ∀ recipient → dialogueAction recipient ≡ answer →
  recipient ≡ Interaction.user
answerRequiresUser Interaction.user _ = refl
answerRequiresUser Interaction.host ()

-- A saved answer is an independent receipt. A preparation can return a
-- draft or another question. Only confirmed publication counts as committed.
data RetryOutcome : Set where
  committed : RetryOutcome
  prepared : RetryOutcome
  followUp : (question context : Text) → RetryOutcome
  invalidResponse : Text → RetryOutcome
  blocked : Text → RepairAction → RetryOutcome

actionAfterRetry : RetryOutcome → Maybe RepairAction
actionAfterRetry committed = nothing
actionAfterRetry prepared = just approveDraft
actionAfterRetry (followUp _ _) = just answer
actionAfterRetry (invalidResponse _) = just inspectCase
actionAfterRetry (blocked _ action) = just action

followUpNeedsAnswer : ∀ question context →
  actionAfterRetry (followUp question context) ≡ just answer
followUpNeedsAnswer _ _ = refl

rejectedRetryNeedsNoAnswer : ∀ detail → actionAfterRetry (invalidResponse detail) ≢ just answer
rejectedRetryNeedsNoAnswer _ ()

find : UUID → R.Diagnostics → Maybe R.Trace
find id [] = nothing
find id (trace ∷ rest) with R.Trace.identity trace ≟UUID id
... | yes _ = just trace
... | no _ = find id rest

latest : R.Diagnostics → Maybe R.Trace
latest traces with reverse traces
... | [] = nothing
... | last ∷ _ = just last

firstFailure : Maybe R.Incident → Maybe UUID
firstFailure nothing = nothing
firstFailure (just savedIncident) = R.Report.diagnosticsId (R.Incident.first savedIncident)

select : Maybe UUID → Maybe UUID → R.Diagnostics → Maybe R.Trace
select (just explicit) _ traces = find explicit traces
select nothing (just first) traces = find first traces
select nothing nothing traces = latest traces

byID : Bool → UUID → R.Diagnostics → Script ℕ
byID raw id traces with find id traces
... | just trace = emit (traceOutput raw (just trace)) 0
... | nothing = ask configured λ where
  false → emit invalidConfig 2
  true → ask (storedTrace id) λ where
    (inj₁ _) → emit databaseUnavailable 5
    (inj₂ result) → emit (traceOutput raw result) 0

byDefault : Bool → Maybe UUID → R.Diagnostics → Script ℕ
byDefault raw nothing traces = emit (traceOutput raw (latest traces)) 0
byDefault raw (just id) traces = byID raw id traces

afterDiagnostics : Bool → Maybe UUID → Bool → Reply readDiagnostics → Script ℕ
afterDiagnostics list id raw (inj₁ error) = emit stateUnavailable 5
afterDiagnostics true id raw (inj₂ traces) = ask configured λ where
  false → emit (attempts raw missingSettings (mergeAttempts [] (map summarize traces))) 0
  true → ask storedAttempts λ where
    (inj₁ _) → emit (attempts raw missingDatabase (mergeAttempts [] (map summarize traces))) 0
    (inj₂ rows) → emit (attempts raw completeList (mergeAttempts rows (map summarize traces))) 0
afterDiagnostics false (just id) raw (inj₂ traces) = byID raw id traces
afterDiagnostics false nothing raw (inj₂ traces) = ask readIncident λ where
  (inj₁ error) → emit stateUnavailable 5
  (inj₂ savedIncident) → byDefault raw (firstFailure savedIncident) traces

diagnostics : Bool → Maybe UUID → Bool → Script ℕ
diagnostics list id raw = ask resolve λ where
  false → emit invalidStatePath 2
  true → ask readDiagnostics (afterDiagnostics list id raw)
```

## Explain a stopped tool call

A tool may answer successfully at the transport level and still require a
decision. For example, two sources disagree about who made a claim. When
the tool returns a reason, show it as the explanation. A later refusal
supersedes an earlier reason. A successful evidence read alone explains
nothing. Without a reason, describe the recorded result and acknowledge
that the cause is missing. Guessing a database outage would send the reader
to the wrong remedy.

```agda
data StopEvidence : Set where
  ordinaryRead : StopEvidence
  stoppedWith : Text → StopEvidence
  stoppedWithoutReason : StopEvidence

-- Consume newest evidence first.
explainStop : List StopEvidence → Maybe Text
explainStop [] = nothing
explainStop (ordinaryRead ∷ rest) = explainStop rest
explainStop (stoppedWith reason ∷ rest) = just reason
explainStop (stoppedWithoutReason ∷ rest) = nothing

latestReasonWins : ∀ reason older →
  explainStop (stoppedWith reason ∷ older) ≡ just reason
latestReasonWins reason older = refl

neverAttributeEarlierFailure : ∀ older →
  explainStop (stoppedWithoutReason ∷ older) ≡ nothing
neverAttributeEarlierFailure older = refl
```

## Which action survives a worker result?

The report keeps one current action per observation and source revision.
Saving an answer replaces that exact question with the draft action if the
review is pending. Otherwise remove the question. When publication is
confirmed, remove the previous action before adding any new question from
the same worker. A later replacement for a different revision is independent.

For example, approving a draft while another observation has an invalid
reply must leave neither observation asking for an answer. A review which
also asks “Would you like to add evidence?” keeps that new question.
Appending only new actions leaves stale ones on screen. Clearing by
observation alone can erase a correction on a later revision. Keying the
update by both fields costs a comparison and preserves those distinctions.

Consider a confirmed review with a new follow-up. Erasing the entire report would
lose that question. Keeping every action would invite a second answer to the old
one. `confirmedKeepsOnlyNewAction` describes the replacement at the selected key.
`otherKeysUnchanged` protects a neighboring incident.

```agda
module ReportUpdate (Action : Set) where
  -- Evaluate the update at each report key. The coordinator supplies
  -- the comparison against the completed worker's observation and revision.
  data Change : Set where
    keep close : Change
    replace : Action → Change

  update : Bool → Change → Maybe Action → Maybe Action
  update false _ old = old
  update true keep old = old
  update true close _ = nothing
  update true (replace action) _ = just action

  completion : Bool → Maybe Action → Change
  completion _ (just new) = replace new
  completion true nothing = close
  completion false nothing = keep

  afterAnswer : Bool → Action → Change
  afterAnswer true _ = close
  afterAnswer false draftAction = replace draftAction

  answerReplacesQuestion : ∀ old draftAction →
    update true (afterAnswer false draftAction) old ≡ just draftAction
  answerReplacesQuestion _ _ = refl

  confirmedKeepsOnlyNewAction : ∀ old new →
    update true (completion true new) old ≡ new
  confirmedKeepsOnlyNewAction _ nothing = refl
  confirmedKeepsOnlyNewAction _ (just _) = refl

  otherKeysUnchanged : ∀ change old → update false change old ≡ old
  otherKeysUnchanged _ _ = refl
```
