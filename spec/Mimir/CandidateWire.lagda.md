# How does a caller distinguish claims from procedures?

Distinguish a reference to an existing identifier from a local declaration.
Guessing from the spelling of a key would make some perfectly valid names
ambiguous.

A candidate declares a procedure but provides a belief payload.
Reject the mismatch.

Inferring the kind from whichever fields happen to appear makes
errors hard to identify.

Names for memory categories occur in serialized proposals. Renaming one in only the
encoder would make saved candidates unreadable. `memoryRoundTrip` checks this
conversion. Then compare `beliefFields` with `patternFields`. The declaration kind
determines which fields have meaning and which validation path follows decoding.

```agda
{-# OPTIONS --safe #-}
-- The review candidate interface uses tagged snake_case variants and the
-- MemoryType enum's capitalized spellings. It is not the MCP query's memory
-- filter grammar. Missing memory_type defaults; explicit null does not.
module Mimir.CandidateWire where

open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; Σ-syntax)
open import Data.Maybe using (just; nothing)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.String using (toList)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)
open import Mimir.LearningCandidates
open import Mimir.Validation hiding (result)
open import Mimir.StructuredValue
open import Mimir.RecordDecoding
open import Mimir.JsonObjects using (DuplicatePolicy; rejectKnownRepeated; keepLast; forbid)
import Mimir.StandardLibrary as Library
import Mimir.PublicInput as Input

memoryText : Memory → Text
memoryText fact = toList "Fact"
memoryText experiential = toList "Experiential"
memoryText working = toList "Working"

readMemoryText : Text → Fault ⊎ Memory
readMemoryText text with text ≟Text toList "Fact"
... | yes _ = inj₂ fact
... | no _ with text ≟Text toList "Experiential"
...   | yes _ = inj₂ experiential
...   | no _ with text ≟Text toList "Working"
...     | yes _ = inj₂ working
...     | no _ = inj₁ (fault [] malformedInput "unknown memory type")

readMemory : Value → Fault ⊎ Memory
readMemory raw = asString raw >>= readMemoryText

memoryRoundTrip : ∀ memory → readMemory (string (memoryText memory)) ≡ inj₂ memory
memoryRoundTrip fact = refl
memoryRoundTrip experiential = refl
memoryRoundTrip working = refl

beliefNames patternNames : List Text
beliefNames = toList "kind" ∷ toList "key" ∷ toList "content" ∷ toList "memory_type" ∷ toList "supporting_passage_id" ∷ []
patternNames = toList "kind" ∷ toList "key" ∷ toList "situation" ∷ toList "approach" ∷ []

beliefFields : Library.Contract → Object.View → Fault ⊎ Candidate
beliefFields library view = required (toList "key") asString view >>= λ name →
  required (toList "content") asString view >>= λ content →
  defaulted (toList "memory_type") experiential readMemory view >>= λ memory →
  defaulted (toList "supporting_passage_id") nothing (λ raw → mapResult just (Input.readUUID library raw)) view >>= λ source →
  inj₂ (belief name content memory source)

```

## When does a belief need a supporting passage?

A proposal can repeat a declaration already stored under the same key.
Only the registry can tell whether the proposal would create a belief.
Tool discovery must therefore describe `supporting_passage_id` as a UUID
required for a new belief and leave it out of the unconditional required
list. A replay must match the stored declaration exactly. Omitting a
previously supplied passage changes the declaration.

Suppose a review omits both that field and the expected review revision.
Requiring a passage immediately hides the missing revision. Instead,
`beliefFields` preserves the omission while the caller completes the
request. If the belief is new, [preparation](ReviewBeliefPreparation.lagda.md)
requires the selected indexed passage before publication. A supplied
`null` is a malformed UUID and fails during decoding. Treating it as
omission would erase that distinction. Direct belief insertion always
creates a belief and retains its separate required field.

The following laws apply to every object after its key, content and memory
type decode. They preserve both the memory type and the passage decision
regardless of which fields appeared first in the input.

```agda
omittedPassage : ∀ library fields name content memory →
  required (toList "key") asString fields ≡ inj₂ name →
  required (toList "content") asString fields ≡ inj₂ content →
  defaulted (toList "memory_type") experiential readMemory fields ≡ inj₂ memory →
  fields (toList "supporting_passage_id") ≡ nothing →
  beliefFields library fields ≡ inj₂ (belief name content memory nothing)
omittedPassage library fields name content memory named written typed absent
  rewrite named | written | typed | absent = refl

malformedPassage : ∀ library fields name content memory raw failure →
  required (toList "key") asString fields ≡ inj₂ name →
  required (toList "content") asString fields ≡ inj₂ content →
  defaulted (toList "memory_type") experiential readMemory fields ≡ inj₂ memory →
  fields (toList "supporting_passage_id") ≡ just raw →
  Input.readUUID library raw ≡ inj₁ failure →
  beliefFields library fields ≡ inj₁ (prependPath (key "supporting_passage_id") failure)
malformedPassage library fields name content memory raw failure named written typed present invalid
  rewrite named | written | typed | present | invalid = refl

patternFields : Object.View → Fault ⊎ Candidate
patternFields view = required (toList "key") asString view >>= λ name →
  required (toList "situation") asString view >>= λ situation →
  required (toList "approach") asString view >>= λ approach →
  inj₂ (patternCandidate name situation approach)

dispatch : Library.Contract → DuplicatePolicy → Value → Text → Fault ⊎ Candidate
dispatch library duplicates raw tag with tag ≟Text toList "belief"
... | yes _ = readRecord forbid duplicates beliefNames (beliefFields library) raw
... | no _ with tag ≟Text toList "pattern"
...   | yes _ = readRecord forbid duplicates patternNames patternFields raw
...   | no _ = inj₁ (fault (key "kind" ∷ []) malformedInput "unknown candidate kind")

decode : Library.Contract → DuplicatePolicy → Value → Fault ⊎ Candidate
decode library duplicates raw = asObject raw >>= λ fields →
  required (toList "kind") asString (Object.normalize fields) >>= dispatch library duplicates raw

-- UUID parsing is supplied by the library contract. The application checks
-- request admission and selected-source publication, not UUID formatting.
checkedDecode : Library.Contract → DuplicatePolicy → Value → Fault ⊎ (Σ[ c ∈ Candidate ] Valid c)
checkedDecode library duplicates raw = validateDecoded validate (decode library duplicates raw)
```
