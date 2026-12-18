# Reading lesson assessments

An assessment identifies a project, belief, scope, and rubric. The current
score uses contributions from reviews that are current for both the source
and the review revision. The belief's visibility and its current assessment
are checked against one database view. An experience correction can make a
contribution inactive even before a new review is submitted.

History preserves each saved contribution and marks whether it is active
at the time of the read. For example, correcting a measured outcome can
leave the original assessment in history while the current score reflects
the replacement. A history page orders entries by review creation time and
then review revision. An omitted count selects all entries after the offset.
The scope and rubric keep unrelated assessments separate.

Score calculation is defined by [AssessmentEvaluation](AssessmentEvaluation.lagda.md).
The [read protocol](LearningQueryProtocol.lagda.md) connects the current score
and history to MCP. [The Rust queries](../../crates/core/src/store/learning.rs)
read revision-owned rows and return the evidence references with history.

Two first reviews share a timestamp. Use the experience ID to
settle their order.

Without the final comparison an offset page can repeat one review
and omit the other.

For two assessments with equal creation time and review revision, order by experience ID. Otherwise page two could show the last assessment on page one again.

Looking at history and calculating current scores require different selections from
the same world. A historical entry can explain a decision even after losing its
authority to affect the score. `Entry` therefore includes the revision and activity
information the reader needs.

```agda
{-# OPTIONS --safe #-}
-- Concrete assessment read projections over the immutable review ledger.
-- Current scores and historical pages deliberately use different selection.
module Mimir.AssessmentRead where

open import Mimir.Collections using (limitResults; validSelection)

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.List using (List; []; _∷_; map; take; drop; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≟_; _≤?_; _<?_; _+_)
open import Data.Integer using (ℤ)
open import Data.Product using (_×_; _,_; proj₁)
import Data.Integer.Properties as Integer
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text; nonblank)
open import Mimir.UUIDGroups using (earlierID; UUID; _≟UUID_)
open import Mimir.SourceReview using (_≟Text_)
import Mimir.AssessmentWrites as Writes
import Mimir.AssessmentSelection as Selection
import Mimir.AssessmentEvaluation as Evaluation
import Mimir.ReviewLedger as Ledger
import Mimir.LearningSchema as Schema
import Mimir.RevisionBounds as Bounds
import Mimir.LearningTargets as Targets
import Mimir.Validation as Validation

record World : Set where
  constructor world
  field
    ledger : Ledger.World
    contributions : List Writes.Row
    createdAt : UUID → ℕ → Maybe ℤ

record Entry : Set where
  constructor entry
  field
    contribution : Writes.Row
    experienceRevision : ℕ
    timestamp : Maybe ℤ
    active : Bool

version : ℕ → List Ledger.Version → Maybe Ledger.Version
version revision [] = nothing
version revision (v ∷ vs) with revision ≟ Ledger.Version.revision v
... | yes same = just v
... | no different = version revision vs

join : World → Writes.Row → Maybe Entry
join w c with version (Writes.Row.revision c)
  (Ledger.World.histories (World.ledger w) (Writes.Row.experience c))
... | nothing = nothing
... | just v = just (entry c (Ledger.Version.source v)
    (World.createdAt w (Writes.Row.experience c) (Writes.Row.revision c))
    (does (Ledger.R.Cell.review state ≟ Writes.Row.revision c) ∧
     does (Ledger.R.Cell.current state ≟ Ledger.Version.source v)))
  where state = Ledger.World.cells (World.ledger w) (Writes.Row.experience c)

matches : Selection.Query → World → Writes.Row → Bool
matches q w c =
  does (Selection.Query.project q ≟Text Ledger.R.Cell.project
    (Ledger.World.cells (World.ledger w) (Writes.Row.experience c))) ∧
  does (Selection.Query.belief q ≟UUID Writes.Row.belief c) ∧
  does (Selection.Query.scope q ≟Text Writes.scope c) ∧
  does (Selection.Query.rubric q ≟Text Writes.rubric c)

select : Selection.Query → World → List Writes.Row → List Entry
select q w [] = []
select q w (c ∷ cs) with matches q w c | join w c
... | true | just e = e ∷ select q w cs
... | _ | _ = select q w cs

activeRows : List Entry → List Writes.Row
activeRows [] = []
activeRows (e ∷ es) with Entry.active e
... | true = Entry.contribution e ∷ activeRows es
... | false = activeRows es

scores : Selection.Query → World → Evaluation.Result
scores q w = Evaluation.assess (activeRows (select q w (World.contributions w)))

data ScoreResult : Set where
  missingScope : ScoreResult
  invalidTarget : Validation.Fault → ScoreResult
  assessed : Selection.Query → Evaluation.Result → ScoreResult

getAssessment : Selection.Query → List Targets.Belief → World → ScoreResult
getAssessment q beliefs w with nonblank (Selection.Query.project q) ∧
  nonblank (Selection.Query.scope q) ∧ nonblank (Selection.Query.rubric q)
... | false = missingScope
... | true with Targets.validate (Selection.Query.project q) beliefs (Selection.Query.belief q ∷ [])
...   | Validation.rejected failure invalid = invalidTarget failure
...   | Validation.accepted valid = assessed q (scores q w)

-- Creation time first, then review revision.
beforeAt : ℤ → ℤ → Entry → Entry → Bool
beforeAt first second a b with first Integer.<? second
... | yes earlier = true
... | no notEarlier with first Integer.≟ second
...   | no different = false
...   | yes same with Writes.Row.revision (Entry.contribution a) ≟ Writes.Row.revision (Entry.contribution b)
...     | yes _ = earlierID (Writes.Row.experience (Entry.contribution a)) (Writes.Row.experience (Entry.contribution b))
...     | no _ = does (Writes.Row.revision (Entry.contribution a) <? Writes.Row.revision (Entry.contribution b))

before : Entry → Entry → Bool
before a b with Entry.timestamp a | Entry.timestamp b
... | just first | just second = beforeAt first second a b
... | _ | _ = false

timestampsPresent : List Entry → Bool
timestampsPresent [] = true
timestampsPresent (e ∷ es) with Entry.timestamp e
... | nothing = false
... | just time = timestampsPresent es

insert : Entry → List Entry → List Entry
insert a [] = a ∷ []
insert a (b ∷ bs) with before a b
... | true = a ∷ b ∷ bs
... | false = b ∷ insert a bs

sort : List Entry → List Entry
sort [] = []
sort (e ∷ es) = insert e (sort es)

record Page : Set where
  constructor mkPage
  field entries : List Entry; nextOffset : Maybe ℕ

page : ℕ → Maybe ℕ → List Entry → Page
page offset limit entries with length (limitResults limit (drop offset entries)) <? length (drop offset entries)
... | yes more = mkPage (limitResults limit (drop offset entries))
  (just (offset + length (limitResults limit (drop offset entries))))
... | no finished = mkPage (limitResults limit (drop offset entries)) nothing

data HistoryResult : Set where
  invalidPage missingProject invalidStoredHistory : HistoryResult
  found : Page → HistoryResult

history : Selection.Query → World → ℕ → Maybe ℕ → HistoryResult
history q w offset limit with validSelection limit ∧ does (offset ≤? Bounds.i64Maximum)
... | false = invalidPage
... | true with nonblank (Selection.Query.project q)
...   | false = missingProject
...   | true with timestampsPresent (select q w (World.contributions w))
...     | false = invalidStoredHistory
...     | true = found (page offset limit (sort (select q w (World.contributions w))))

-- History returns the original immutable payload, not a re-evaluated review.
payload : Entry → Schema.Assessment
payload e = Writes.Row.payload (Entry.contribution e)

```

Hiding an inactive row from the display would not prevent an accumulator from using
it. This law targets contribution eligibility directly. `readPreservesState`
separately checks that asking for a score cannot reactivate the row.

```agda
inactiveCannotContribute : ∀ e es → Entry.active e ≡ false → activeRows (e ∷ es) ≡ activeRows es
inactiveCannotContribute e es proof rewrite proof = refl

-- Both read interfaces return values without a write transition.
readScores : Selection.Query → List Targets.Belief → World → World × ScoreResult
readScores q beliefs w = w , getAssessment q beliefs w

readPreservesState : ∀ q beliefs w → proj₁ (readScores q beliefs w) ≡ w
readPreservesState q beliefs w = refl
```
