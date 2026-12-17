# Which questions require a consistent read?

Distinguish a single snapshot from a sequence of reads. A later history request
can legitimately include a review absent from an earlier lookup.

A reader must be able to associate a review with the observation it judged. Use a
consistent view for a combined history. Keep current lookups distinct from
requests for every revision. A failed read must remain distinguishable from an
empty successful result.

**Example.** A correction commits while someone opens history. Showing its new
review beside only the older observation would invent a contradiction. Read both
histories together.

**Tradeoffs.** Separate reads can be cheaper when only one result is wanted. For a
combined history they can cross a commit. Taking a consistent view constrains the
read and prevents mismatched records.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Read protocols use a separate committed snapshot for each successful SELECT.
-- A transaction handle does not imply a repeatable snapshot at READ COMMITTED.
module Mimir.LearningQueryProtocol where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.List using (List; []; _∷_; map; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≤?_)
open import Mimir.UUIDGroups using (UUID)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤)
open import Mimir.Text using (Text; nonblank)
open import Relation.Nullary using (does)
import Mimir.Effects as Effects
import Mimir.LearningStore as Store
import Mimir.ReviewPreparationPublication as Publication
import Mimir.ReviewObservation as Observation
import Mimir.ExperienceRead as Experiences
import Mimir.LearningHistory as History
import Mimir.LearningHistoryWire as RawHistory
import Mimir.AssessmentRead as Assessment
import Mimir.AssessmentSelection as Selection
import Mimir.LearningAssessmentQueries as AssessmentView
import Mimir.LearningRecompute as Recompute
import Mimir.LearningTargets as Targets
import Mimir.RevisionBounds as Bounds
import Mimir.Validation as Validation
open import Mimir.Collections using (validSelection)

data Request : Set where
  experience currentReview history : UUID → Request
  pending : Maybe Text → Maybe ℕ → List UUID → Request
  score : Selection.Query → Request
  assessmentHistory : Selection.Query → ℕ → Maybe ℕ → Request

data Statement : Set where
  currentOf reviewOf : UUID → Statement
  pendingRows : Maybe Text → Maybe ℕ → List UUID → Statement
  scoreSnapshot : Selection.Query → Statement
  historicalScores : Selection.Query → ℕ → Maybe ℕ → Statement

data Effect : Set where
  beginRead : Effect
  readReviewHeader : UUID → Effect
  readHistory : UUID → Effect
  select : Maybe ℕ → Statement → Effect
  dropTransaction : ℕ → Effect

Reply : Effect → Set
Reply beginRead = Text ⊎ ℕ
Reply (readReviewHeader _) = Text ⊎ Maybe RawHistory.Current
Reply (readHistory _) = Text ⊎ History.Rows
Reply (select handle statement) = Text ⊎ Store.World
Reply (dropTransaction tx) = ⊤

module E = Effects.Protocol Effect Reply
open E

data Result : Set where
  failed invalidRequest : Text → Result
  invalidTarget : Validation.Fault → Result
  experienceResult : Maybe Observation.Snapshot → Result
  reviewResult : Maybe History.CurrentReview → Result
  rawReviewResult : UUID → Maybe RawHistory.Current → Result
  historyResult : History.Result → Result
  pendingResult : Experiences.Result → Result
  scoreResult : Assessment.ScoreResult → Result
  assessmentHistoryResult : Assessment.HistoryResult → Result

close : Maybe ℕ → Result → Script Result
close nothing result = done result
close (just tx) result = ask (dropTransaction tx) (λ _ → done result)

read : Maybe ℕ → Statement → (Store.World → Script Result) → Script Result
read handle statement next = ask (select handle statement) receive
  where
  receive : Text ⊎ Store.World → Script Result
  receive (inj₁ failure) = close handle (failed failure)
  receive (inj₂ observed) = next observed

start : Request → Script Result
start (experience id) = read nothing (currentOf id) (λ observed →
  done (experienceResult (Experiences.get id (Store.World.current observed))))
start (currentReview id) = ask (readReviewHeader id) λ where
  (inj₁ error) → done (failed error)
  (inj₂ current) → done (rawReviewResult id current)
start (history id) = ask (readHistory id) λ where
  (inj₁ error) → done (failed error)
  (inj₂ observed) → done (historyResult (History.getHistory id observed))
start (pending project limit excluded) with validSelection limit
... | false = done (pendingResult Experiences.invalidLimit)
... | true = read nothing (pendingRows project limit excluded) (λ observed →
  done (pendingResult (Experiences.pendingExperiences project limit excluded (Store.World.current observed))))
start (score q) with nonblank (Selection.Query.project q) ∧
  nonblank (Selection.Query.scope q) ∧ nonblank (Selection.Query.rubric q)
... | false = done (scoreResult Assessment.missingScope)
... | true = read nothing (scoreSnapshot q) λ observed →
  finish (Assessment.getAssessment q
    (map Recompute.target (Recompute.beliefs (Publication.World.nodes (Store.World.publication observed))))
    (AssessmentView.view observed))
  where
  finish : Assessment.ScoreResult → Script Result
  finish (Assessment.invalidTarget fault) = done (invalidTarget fault)
  finish result = done (scoreResult result)
start (assessmentHistory q offset limit) with validSelection limit ∧ does (offset ≤? Bounds.i64Maximum)
... | false = done (assessmentHistoryResult Assessment.invalidPage)
... | true with nonblank (Selection.Query.project q)
...   | false = done (assessmentHistoryResult Assessment.missingProject)
...   | true = read nothing (historicalScores q offset limit) (λ observed →
  done (assessmentHistoryResult (AssessmentView.history q observed offset limit)))
```
