# Which log entries survive a storage limit?

Suppose two workers report failures at the same instant. A reader must be able to
tell which message belongs to which operation. Writing fragments without
coordinating the workers saves buffering but can splice two messages together. The
protocol requires the writer to hold the lock across the read and append.

```agda
{-# OPTIONS --safe #-}
-- Complete log entries are appended without rotation, truncation or retention
-- deletion. Restoration needs a receipt. A failed restoration leaves
-- the length unknown until another writer measures the file.
module Mimir.OperationalLogProtocol where

open import Data.List using (List; []; _∷_; _++_)
import Data.Sum
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text)
open import Mimir.Bits using (Byte) public

Contents = List Byte

module For (directory : Text) where
  data Event : Set where
    acquired : Text → Text → Event
    lockFailed : Text → Text → Event
    read : Text → Contents → Event
    appended : Text → List Byte → Event
    appendFailed : Text → List Byte → Text → Event
    restoreFailed : Text → Text → Event
    restored : Text → Contents → Event
    released : Text → Event

  data Outcome : Set where
    written : Contents → Outcome
    failed : Text → Contents → Outcome
    uncertain : Text → Text → Outcome

```

A successful append leaves every old byte followed by the entire entry.
A failed append may have written a prefix. While holding the lock, the
writer tries to restore the previous length. Only a successful restoration
justifies saying the old bytes survived intact.

If storage refuses both writes, record both errors and release ownership.
For example, a disk failure can leave half a line in the file. Replaying
that line might duplicate it. Truncating later from the old length could
erase another worker's report. The next writer measures the file under
its own lock and appends only its new entry. It cannot certify or replay
the damaged entry. Logging failure leaves review available.

```agda
  data Attempt (entry : List Byte) : List Event → Outcome → Set where
    acquisitionFailed : ∀ before error →
      Attempt entry (lockFailed directory error ∷ []) (failed error before)
    appendRejected : ∀ handle before error →
      Attempt entry
        (acquired directory handle ∷ read handle before ∷
         appendFailed handle entry error ∷ restored handle before ∷ released handle ∷ [])
        (failed error before)
    restorationRejected : ∀ handle before appendError restoreError →
      Attempt entry
        (acquired directory handle ∷ read handle before ∷
         appendFailed handle entry appendError ∷ restoreFailed handle restoreError ∷ released handle ∷ [])
        (uncertain appendError restoreError)
    appendedComplete : ∀ handle before →
      Attempt entry
        (acquired directory handle ∷ read handle before ∷
         appended handle entry ∷ released handle ∷ [])
        (written (before ++ entry))

  writtenRequiresReceipts : ∀ entry events after → Attempt entry events (written after) →
    Σ Text (λ handle → Σ Contents (λ before →
      events ≡ (acquired directory handle ∷ read handle before ∷ appended handle entry ∷ released handle ∷ []) ×
      after ≡ before ++ entry))
  writtenRequiresReceipts entry events after (appendedComplete handle before) =
    handle , before , refl , refl

  -- The entire previous contents and entire entry remain in order. No file
  -- count, byte quota or clipped-entry operation exists in this contract.
  completeEntryRetained : ∀ entry events after → Attempt entry events (written after) →
    Σ Contents (λ before → after ≡ before ++ entry)
  completeEntryRetained entry events after (appendedComplete handle before) = before , refl

  failureHasReleasedOwnership : ∀ entry events error after → Attempt entry events (failed error after) →
    (events ≡ (lockFailed directory error ∷ [])) Data.Sum.⊎
    Σ Text (λ handle → Σ Contents (λ before →
      events ≡ (acquired directory handle ∷ read handle before ∷ appendFailed handle entry error ∷
        restored handle before ∷ released handle ∷ []) × after ≡ before))
  failureHasReleasedOwnership entry events error after (acquisitionFailed before error) = Data.Sum.inj₁ refl
  failureHasReleasedOwnership entry events error after (appendRejected handle before error) =
    Data.Sum.inj₂ (handle , before , refl , refl)

  bothFailuresReported : ∀ entry events a b → Attempt entry events (uncertain a b) →
    Σ Text (λ h → Σ Contents (λ old → events ≡
      (acquired directory h ∷ read h old ∷ appendFailed h entry a ∷
       restoreFailed h b ∷ released h ∷ [])))
  bothFailuresReported _ _ _ _ (restorationRejected h old _ _) = h , old , refl

  freshAppend : ∀ damaged events a b entry later after →
    Attempt damaged events (uncertain a b) → Attempt entry later (written after) →
    Σ Text (λ h → Σ Contents (λ observed →
      later ≡ (acquired directory h ∷ read h observed ∷ appended h entry ∷ released h ∷ []) ×
      after ≡ observed ++ entry))
  freshAppend _ _ _ _ _ _ _ _ (appendedComplete h observed) = h , observed , refl , refl
```
