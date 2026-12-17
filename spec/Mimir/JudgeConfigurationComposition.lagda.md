# Which settings must be checked together?

Start with the same settings selected for the rest of the application. A separate
search for judge settings could connect the watcher to another project.

Resolve one configuration source. Distinguish a missing value from an invalid one.
Check the format version and the whole proposed configuration before replacing
working settings. An inspection leaves the file alone. A failed edit must not be
advertised as a successful upgrade.

**Example.** A user changes the database port and supplies an invalid second
setting. Applying the port alone could redirect the next session. Reject the
combination and let the user correct it together.

**Tradeoffs.** Applying each field as it arrives would let independent edits
succeed sooner. A later error would leave an ambiguous mix of settings. Checking
the entire change takes more preparation and makes failure predictable.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Judge configuration reuses the core loader; it does not silently accept an
-- invented Core.Config at the coreLoad effect. Native paths preserve bytes.
module Mimir.JudgeConfigurationComposition where

open import Data.Bool using (Bool)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.String using (toList)
import Mimir.StandardLibrary as Conversion
import Mimir.JudgeConfiguration as Judge
import Mimir.ConfigurationProtocol as Core
import Mimir.ConfigurationPath as Path
import Mimir.UnixMetadata as Metadata

module Compose (conversion : Conversion.Contract) (sizeMaximum : ℕ) (libraries : Judge.Libraries)
  (unix : Bool) (owner : Metadata.UserId) where
  module J = Judge.Load conversion sizeMaximum libraries unix owner
  module C = Core.Run sizeMaximum

  data Receipt : (effect : J.Effect) → J.Reply effect → Set where
    cwd : ∀ reply → Receipt J.cwd reply
    metadata : ∀ path reply → Receipt (J.lstat path) reply
    loaded : ∀ path events config → Core.P.Runs (C.loadFrom (Path.native path)) events (inj₂ config) →
      Receipt (J.coreLoad path) (inj₂ config)
    failed : ∀ path events failure → Core.P.Runs (C.loadFrom (Path.native path)) events (inj₁ failure) →
      Receipt (J.coreLoad path) (inj₁ (toList "unable to load config"))

  data Runs : J.P.Script J.Result → List J.P.Event → J.Result → Set where
    returned : ∀ result → Runs (J.P.done result) [] result
    replied : ∀ effect continuation reply events result → Receipt effect reply → Runs (continuation reply) events result →
      Runs (J.P.ask effect continuation) ((effect , reply) ∷ events) result
```
