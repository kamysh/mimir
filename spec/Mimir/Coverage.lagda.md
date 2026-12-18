# When is the behavior inventory complete?

Use the checkout selected when invoking the check. For example, a shared
build directory may reuse a checker built in a different worktree. A
compiled path is convenient but can silently certify the wrong files.
Resolve the root from the working directory of the running check.

Enumerate every Rust source under each workspace crate's src directory.
A new file needs an explicit classification, including test helpers.
Every production entry needs a reachable literate specification. Check
both existing and completion references in the operation and lifecycle
catalogues. Resolve short module names under spec/Mimir. Reject duplicates,
unknown paths and non-literate modules.

For example, adding the code that pages a judge result without adding
its inventory row must fail even if all previously known files still exist.
Checking just the catalogue is faster but cannot discover omissions.
Requiring a row for tests adds maintenance work yet keeps exclusions
visible. A successful inventory establishes linkage only. Behavioral
equivalence still needs separate review and execution evidence.

The most dangerous inventory error is an omitted source near the end of a long list.
Sampling the first few paths would give false confidence. `Inventory` folds two
questions separately over sources and references. The induction in `omitted`
consumes any prefix before reaching the missing entry. Its premise depends on an
accurate `listedOnce` predicate and an input list that actually contains the path.
Discovery of every file remains outside the lemma.

```agda
{-# OPTIONS --safe #-}
module Mimir.Coverage where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module Inventory {Path : Set} (listedOnce reachable : Path → Bool) where
  every : (Path → Bool) → List Path → Bool
  every f [] = true
  every f (x ∷ xs) = f x ∧ every f xs

  accept : List Path → List Path → Bool
  accept sources references = every listedOnce sources ∧ every reachable references

  omitted : ∀ prefix x rest refs → listedOnce x ≡ false →
    accept (Data.List._++_ prefix (x ∷ rest)) refs ≡ false
  omitted [] x rest refs absent rewrite absent = refl
  omitted (y ∷ ys) x rest refs absent with listedOnce y
  ... | false = refl
  ... | true = omitted ys x rest refs absent
```
