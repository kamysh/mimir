# Who can answer this question?

A new question identifies a missing fact or a decision about the observation.
Ask one direct question and explain the gap separately. A fact can concern
the past. For example, “Did you save the review before the outage?” asks about
a past event. “Could the review be saved by Mimir?” requests host work and
cannot enter the queue. An explanation that no action is needed is a finding.

Use controlled openings in the evaluator protocol. The first word identifies
the form of the question. A decision can also be expressed as a choice.
Require one nonempty subject, one final question mark and context. This costs
the evaluator some freedom of phrasing. A correction can restate the same
need. Searching the body for words such as save would suppress real facts.
An unrestricted request would accept commands. The grammar checks form and
the declared responsibility. It cannot prove the truth or relevance of a
natural language premise. Only the human can supply the actual answer.
Historical dialogue is read separately and never grants fresh authority.

A question mark alone admits “Will you run this tool?” and even meaningless
punctuation. `openings` makes acceptable beginnings depend on the declared kind of
need. `direct` checks the end of the trimmed text before comparing the beginning.
The extra restriction can turn away a perfectly reasonable paraphrase. It makes the
accepted shape predictable.

`noContext` rules out acceptance without an explanation. `requiresDirectQuestion`
establishes a necessary syntactic condition. Neither proves that the answer really
requires a human or that the explanation is true.

```agda
{-# OPTIONS --safe #-}
module Mimir.QuestionAdmission where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.List using (List; []; _∷_; reverse; map)
open import Data.String using (toList)
open import Data.Char using (_≟_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text; trim; nonblank)
open import Mimir.AgentInteraction using (NeedKind; fact; decision)

openings : NeedKind → List Text
openings fact = map toList ("Which " ∷ "What " ∷ "When " ∷ "Where " ∷ "Who " ∷ "Why " ∷ "Did " ∷ [])
openings decision = map toList ("Which " ∷ "What " ∷ "Should " ∷ "Would you like " ∷ [])

single : Text → Bool
single [] = true
single ('?' ∷ _) = false
single (_ ∷ xs) = single xs

matches : Text → Text → Bool
matches [] rest = nonblank rest ∧ single rest
matches (_ ∷ _) [] = false
matches (c ∷ cs) (d ∷ ds) with c ≟ d
... | yes _ = matches cs ds
... | no _ = false

oneOf : List Text → Text → Bool
oneOf [] _ = false
oneOf (p ∷ ps) body = matches p body ∨ oneOf ps body

direct : NeedKind → Text → Bool
direct need question with reverse (trim question)
... | '?' ∷ rest = oneOf (openings need) (reverse rest)
... | _ = false

accept : NeedKind → Text → Text → Bool
accept need question context = nonblank context ∧ direct need question

noContext : ∀ need question context → nonblank context ≡ false →
  accept need question context ≡ false
noContext need question context empty rewrite empty = refl

requiresDirectQuestion : ∀ need question context → accept need question context ≡ true →
  direct need question ≡ true
requiresDirectQuestion need question context with nonblank context
... | true = λ valid → valid
... | false = λ ()
```
