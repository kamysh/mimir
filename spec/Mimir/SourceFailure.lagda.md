# What location and input explain a failure?

Preserve the stage at which a source failed. A failure to read a file calls for a
different remedy from a syntax error in a file that was read successfully.

Identify the failing operation and retain enough information for diagnosis under
the configured retention policy. Distinguish a missing limit from a zero limit.
Keep local operational information separate from durable task data. Respect the
rejection rule for invalid replies.

**Example.** If an old log entry is removed to honor a size limit, its unresolved
review must still appear as pending. If the logger cannot start, report that
condition without claiming the review itself failed.

**Tradeoffs.** Keeping everything forever helps investigation but consumes
unbounded disk space. Bounded operational history can lose old detail and protects
the records needed to continue work.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Status records retain the failure location, reported cause and input byte count.
module Mimir.SourceFailure where

open import Data.List using (List; _++_; length)
open import Data.Nat using (ℕ)
open import Data.String using (toList)
open import Mimir.Bits using (Byte)
open import Mimir.Text using (Text)
import Mimir.StandardLibrary as Library

record Failure : Set where
  constructor failure
  field stage detail : Text
        totalBytes : ℕ

display : Failure → Text
display result = Failure.stage result ++ (toList ": " ++ Failure.detail result)

module Current (library : Library.Contract) where
  input : Text → List Byte → Text → Failure
  input stage source detail = failure stage detail (length source)

  json : Text → List Byte → Library.JSONError → Failure
  json stage source error = input stage source (Library.JSONError.message error)
```
