# What counts as an independent source?

Direct insertion requires an independent source. A report that a procedure worked
belongs to experience review. Turning that report straight into a belief skips
assessment.

Distinguish a direct instruction or document from a conclusion drawn by reviewing
an incident. Keep the source and the supporting passage with the claim. Prepare
required search data before publishing. A caller must be able to follow a claim
back to the evidence that justified it.

**Example.** A deployment guide requires a backup. Store the guide reference and
the paragraph that says so. A single successful deployment cannot by itself
establish that the guide requires a backup.

**Tradeoffs.** Saving free text immediately is fast and can work without a
document index. It leaves the reader unable to check authority. Requiring support
can delay publication but permits later explanation and correction.

## Formal specification

```agda
{-# OPTIONS --safe #-}
module Mimir.IndependentProvenance where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.String using (toList)
open import Relation.Nullary using (does)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)
import Mimir.LearningCandidates as Candidates
import Mimir.Validation as Validation

data Basis : Set where userInstruction document : Basis

record Provenance : Set where
  constructor provenance
  field basis : Basis; reference : Text

validate : (p : Provenance) → Validation.Checked (Candidates.Trimmed (Provenance.reference p))
validate p = Candidates.checkTrimmed (Provenance.reference p)

record Stored : Set where
  constructor stored
  field basis reference : Maybe Text

absent : Maybe Text → Bool
absent nothing = true
absent (just value) = does (value ≟Text toList "null")

data Read : Set where
  noProvenance malformed : Read
  found : Provenance → Read

decode : Stored → Read
decode s with Stored.basis s | Stored.reference s
... | just basis | just reference with does (basis ≟Text toList "user_instruction")
...   | true = found (provenance userInstruction reference)
...   | false with does (basis ≟Text toList "document")
...     | true = found (provenance document reference)
...     | false with absent (just basis) ∧ absent (just reference)
...       | true = noProvenance
...       | false = malformed
decode s | nothing | nothing = noProvenance
decode s | nothing | just reference with absent (just reference)
... | true = noProvenance
... | false = malformed
decode s | just basis | nothing with absent (just basis)
... | true = noProvenance
... | false = malformed
```
