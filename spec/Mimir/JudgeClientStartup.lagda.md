# Who cleans up a client that cannot start?

Own the child from launch through negotiation. When negotiation fails, clean up
that child before retrying. A second child would otherwise outlive the failed
attempt.

Establish a compatible session before allowing work. Check advertised
capabilities, versions and required fields. Limit evidence to the selected subject
and permitted scope. Keep preparation separate from publication authority. Close
owned resources after a refusal, cancellation or failed handshake.

**Example.** A reviewer for project Birch asks for a private claim from project
Pine. Even if the underlying service can read it, reject the request in this
review. A missing optional search capability may reduce the evidence available
without changing the project boundary.

**Tradeoffs.** Forwarding every service operation offers flexibility but gives an
evaluator unrelated access. A restricted catalogue needs explicit compatibility
checks and keeps responsibility for publication with the application.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Spawn, handshake, and cleanup share one owned child. Failed initialization
-- drops that child before returning; success retains it for the whole batch.
module Mimir.JudgeClientStartup where

open import Data.List using (List; []; _∷_)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Mimir.Text using (Text)
import Mimir.StandardLibrary as Conversion
import Mimir.McpClientTransport as Transport
import Mimir.JudgeMcpLifecycle as Client
import Mimir.JudgeHandshake as Handshake
import Mimir.JudgeHandshakeBinding as Binding
import Mimir.JudgeRevision as Revision
import Mimir.UnixPath as Path
import Mimir.Validation as Validation

module Run (conversion : Conversion.Contract) (diagnostics : Transport.Diagnostics conversion)
  (contract model : ℕ) (program : Text) (arguments : List Text) (config : Path.Path) where
  private
    module H = Handshake.Contract contract model
    module B = Binding.Bound conversion diagnostics contract model

  data Started : Revision.Error ⊎ H.Ready → Data.Maybe.Maybe Client.Client → Set where
    spawnFailed : ∀ events detail → Client.Runs (Client.start program arguments config) events (inj₁ detail) →
      Client.ownerAfter Client.absent events ≡ Client.absent →
      Started (inj₁ (Revision.error detail nothing)) nothing
    startupCleanupRecovered : ∀ events detail cleanup →
      Client.Runs (Client.start program arguments config) events (inj₁ detail) →
      Client.Runs (Client.cancelOwned (Client.ownerAfter Client.absent events)) cleanup (inj₂ tt) →
      Started (inj₁ (Revision.error detail nothing)) nothing
    handshakeFailed : ∀ events owned calls after failure cleanup →
      Client.Runs (Client.start program arguments config) events (inj₂ owned) →
      B.Runs owned H.start calls after (inj₁ failure) →
      Client.Runs (Client.dropClient after) cleanup (inj₂ tt) →
      Started (inj₁ (Revision.error (Validation.Fault.explanation failure) nothing)) nothing
    ready : ∀ events owned calls after result →
      Client.Runs (Client.start program arguments config) events (inj₂ owned) →
      B.Runs owned H.start calls after (inj₂ result) →
      Started (inj₂ result) (Data.Maybe.just after)
```
