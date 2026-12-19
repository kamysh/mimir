# How upgrades preserve searchable memory

A review committed before vector preparation was introduced may have a
belief and no vector. Replaying the review skips existing identities and
cannot repair it. At watcher startup and sixty seconds after each pass, inspect local
embeddings. Explicit Reembedding remains a single atomic command. Leave remote providers under explicit
operator control because they transmit stored text and can incur charges.
Do this outside the search request. Failure must be visible and leave the
original records available for retry. A change to one source invalidates its own preparation. An empty selection needs no inference.

```agda
{-# OPTIONS --safe #-}
module Mimir.SearchMaintenance where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

data Action : Set where
  skip restore retry : Action

startup : Bool → Bool → Bool → Action
startup false _ _ = skip
startup true false _ = skip
startup true true true = restore
startup true true false = retry

safeRestore : ∀ local missing unchanged →
  startup local missing unchanged ≡ restore → unchanged ≡ true
safeRestore false _ _ ()
safeRestore true false _ ()
safeRestore true true true p = refl
safeRestore true true false ()

remotePrivate : ∀ missing unchanged → startup false missing unchanged ≡ skip
remotePrivate missing unchanged = refl
```

## Why does each missing belief get its own repair decision?

Suppose 10,000 vectors are missing. While the encoder works, someone deletes
the last claim. Treating the whole backlog as a single command would throw
away the first 9,999 results. Repeating that pattern would defeat the
progress obligation in ServiceQueue. Instead take a finite pass in durable
graph vertex order. Newly created vertices join behind existing work.
Prepare up to 48 claims outside the write lock, with at most eight windows
in a model invocation. At commit recheck each identity, eligibility, exact
input and current receipt. Publish only still outstanding claims. A stale
entry never vetoes its neighbours. If preparation or a transaction fails,
retry the group as individual jobs so an isolated failure cannot withhold
unrelated work. A later pass reconstructs outstanding work from receipts.
This bounds uncommitted work on restart and keeps inference off search.

The service opportunity is a successful local encoder and database round.
A failed provider or transaction consumes no position. Here a single job
uses the same decision as startup, independently of every other job.
The list equation expresses that changing any suffix has no effect on
earlier decisions, including at transaction boundaries.

```agda
record Job : Set where
  constructor job
  field outstanding sameSource : Bool

decisions : Bool → List Job → List Action
decisions local [] = []
decisions local (job missing unchanged ∷ rest) =
  startup local missing unchanged ∷ decisions local rest

independent : ∀ local before after →
  decisions local (before ++ after) ≡ decisions local before ++ decisions local after
independent local [] after = refl
independent local (job missing unchanged ∷ rest) after =
  cong (startup local missing unchanged ∷_) (independent local rest after)
```

## Reading just the active supersessions

A review can include long quotations. Eligibility needs only its superseded
identities. Project them from active revisions inside each read transaction.
A cached set outside the transaction risks retaining a retracted decision.
For example, correcting a review to remove its sole supersession must make
the belief eligible on the next snapshot. The projection below commutes
with concatenation for arbitrary review payloads and identity types. It
preserves even repeated declarations before conversion to a membership set.
The provider boundary in RetrievalProgress still discards the first snapshot.

```agda
record Review (I P : Set) : Set where
  field ids : List I
        payload : P

project : ∀ {I P} → List (Review I P) → List I
project [] = []
project (r ∷ rs) = Review.ids r ++ project rs

open import Data.List.Properties using (++-assoc)

partition : ∀ {I P} (xs ys : List (Review I P)) →
  project (xs ++ ys) ≡ project xs ++ project ys
partition [] ys = refl
partition (r ∷ xs) ys rewrite partition xs ys =
  Relation.Binary.PropositionalEquality.sym (++-assoc (Review.ids r) (project xs) (project ys))
```
