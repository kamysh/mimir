# Which local records may an operation touch?

Keep incident recording separate from observing time. Reading the clock alone
cannot establish that a failure has been recorded.

Inspecting status must leave the saved incident untouched.

Combining inspection with cleanup reduces calls but loses
evidence during diagnosis.

A clock reading can timestamp both a successful attempt and a failed one. Inferring
success from that timestamp would allow a local status read to masquerade as an
incident update. `IncidentExecution` gives the recording operation its own failed
and applied cases. The surrounding host protocol decides when to request it.

```agda
{-# OPTIONS --safe #-}
-- Incident recording is an external operation. Its successful decision is
-- determined by the report and the evidence supplied by review readback.
module Mimir.JudgeStateOperations where

open import Data.Maybe using (Maybe)
open import Data.Product using (proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Mimir.Text using (Text)
import Mimir.JudgeAcknowledgement as Acknowledgement
import Mimir.JudgeIncident as Incident
import Mimir.JudgeStateRecords as Records
import Mimir.UUIDGroups as UUID

module R = Records.Over UUID.UUID
module I = Incident.Over UUID.UUID UUID._≟UUID_ Acknowledgement.BatchEvidence

data IncidentExecution (report : R.Report)
  (confirmation : Maybe (Acknowledgement.BatchEvidence (R.Report.selectedIds report))) : Text ⊎ ⊤ → Set where
  failed : ∀ detail → IncidentExecution report confirmation (inj₁ detail)
  applied : ∀ before after → after ≡ proj₁ (I.decide report before confirmation) →
    IncidentExecution report confirmation (inj₂ tt)
```
