# What can the evaluator cite?

Mimir supplies an ordered index of the evidence for the selected observation.
Each entry describes its original position, whether it contains nonblank
text, and who reportedly supplied it. The index starts at zero. Evidence
positions and item identifiers answer different questions. Keep empty entries
in place so later references do not move. Share the same index with the
initial assessment and any correction.

The first entry is the agent’s account of a deployment. The
second is a user’s report that the deployment was unwanted. An agent may
cite the first entry for what it attempted. The second can support a separate
judgment about benefit. A success message alone cannot establish benefit.
The provenance label is supplied by the caller. It never certifies accuracy.

One source label for an entire observation is compact and
is all that older records supply. When individual sources exist, copying
that label over them can turn an agent’s account into apparent independent
support. Use only the corresponding individual label in that case. If an
entry is missing its source, show unknown provenance. Never borrow from
the next entry. Validate correspondence before accepting a review through
[the observation contract](ExperienceSchema.lagda.md). An index supplies
no score, relevance decision or evidence weight.

Consider two identical sentences, one copied from a tool result and one written by
an agent. Matching by text would attach the same credibility to both. `enumerate`
keeps a position even for repeated evidence. With individual sources it advances one
source for each sentence. A shared label stays in force for the whole list.

```agda
{-# OPTIONS --safe #-}
module Mimir.ReviewEvidence where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Mimir.SourceSchema using (Source; Provenance; userFeedback; agentReport; toolResult)
open import Mimir.ExperienceSchema using (Experience)
open import Mimir.Text using (Text; nonblank)

data Origin : Set where
  shared : Provenance → Origin
  individual : List Source → Origin

label : Origin → Maybe Provenance
label (shared origin) = just origin
label (individual []) = nothing
label (individual (recordedSource ∷ _)) = just (Source.provenance recordedSource)

next : Origin → Origin
next (individual (_ ∷ rest)) = individual rest
next origin = origin

outsideAgent : Maybe Provenance → Bool
outsideAgent (just userFeedback) = true
outsideAgent (just toolResult) = true
outsideAgent _ = false

record Entry : Set where
  constructor entry
  field index : ℕ
        present : Bool
        provenance : Maybe Provenance
  nonAgent : Bool
  nonAgent = outsideAgent provenance

enumerate : ℕ → Origin → List Text → List Entry
enumerate _ _ [] = []
enumerate position origin (text ∷ rest) =
  entry position (nonblank text) (label origin) ∷ enumerate (suc position) (next origin) rest

originOf : Experience → Origin
originOf e with Experience.sources e
... | [] = shared (Experience.provenance e)
... | first ∷ rest = individual (first ∷ rest)

entries : Experience → List Entry
entries e = enumerate zero (originOf e) (Experience.evidence e)

sameSize : ∀ position origin evidence →
  length (enumerate position origin evidence) ≡ length evidence
sameSize _ _ [] = refl
sameSize position origin (_ ∷ rest) = cong suc (sameSize (suc position) (next origin) rest)

advance : ∀ {A : Set} → ℕ → List A → List A
advance zero xs = xs
advance (suc n) [] = []
advance (suc n) (_ ∷ rest) = advance n rest

skip : ℕ → ℕ → ℕ
skip zero start = start
skip (suc n) start = skip n (suc start)

advanceSource : ℕ → Origin → Origin
advanceSource zero origin = origin
advanceSource (suc n) origin = advanceSource n (next origin)

preservesEveryPosition : ∀ offset start origin evidence →
  advance offset (enumerate start origin evidence) ≡
    enumerate (skip offset start) (advanceSource offset origin) (advance offset evidence)
preservesEveryPosition zero _ _ _ = refl
preservesEveryPosition (suc _) _ _ [] = refl
preservesEveryPosition (suc n) start origin (_ ∷ rest) =
  preservesEveryPosition n (suc start) (next origin) rest

```

Running out of individual labels is observable. The remaining positions carry no
label, so an agent cannot gain independent corroboration by exhausting the list.
Only a user or tool origin passes `outsideAgent`. That classification describes the
supplied provenance and makes no judgment about factual accuracy.

```agda
noFallback : ∀ offset → label (advanceSource offset (individual [])) ≡ nothing
noFallback zero = refl
noFallback (suc n) = noFallback n

emptyRemainsEmpty : ∀ offset → advanceSource offset (individual []) ≡ individual []
emptyRemainsEmpty zero = refl
emptyRemainsEmpty (suc n) = emptyRemainsEmpty n

individualPositions : ∀ offset sources →
  advanceSource offset (individual sources) ≡ individual (advance offset sources)
individualPositions zero _ = refl
individualPositions (suc n) [] = emptyRemainsEmpty n
individualPositions (suc n) (_ ∷ rest) = individualPositions n rest
```
