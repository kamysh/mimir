# What location and input explain a failure?

Preserve the stage at which a source failed. A failure to read a file calls for a
different remedy from a syntax error in a file that was read successfully.

A missing file and an invalid line in a readable file require
different corrections.

One load error is easier to propagate but forces the operator to
guess where to look.

A parser may report a position measured in bytes while the operator sees characters.
`Failure` keeps the input extent with the explanation. `display` is the human
projection. Retaining the structured failure lets a caller distinguish a read
problem from an error in the supplied JSON without interpreting the wording.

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
