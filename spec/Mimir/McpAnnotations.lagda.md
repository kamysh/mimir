# What can a tool call change?

An intervention projects a change in memory. Propagation writes the resulting
probabilities. Giving both tools the same label would hide this difference.
Adding support creates an edge, whereas a defeat also propagates and evidence
can recompute existing beliefs. Recording an experience can correct an earlier
revision. Reviewing it can replace beliefs and request fresh embeddings.

The managed store is closed. A query that may send text to an embedding provider
is open even on a machine currently configured for local inference. Loading a
document replaces its passages and clearing one resolves a filesystem path.
Both interact with the world outside the store. A repeat can encounter changed
files or further consequences, so the catalogue makes no general retry promise
for writes.

A client can grant permission separately. Changing that permission must never
change the effects advertised by the server. The catalogue covers every legal
argument, including optional arguments. An exhaustive match makes a new tool
a decision the author must make before Agda accepts the catalogue.

```agda
{-# OPTIONS --safe #-}
module Mimir.McpAnnotations where

open import Data.Bool using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Mimir.ToolCatalog as C

open C using (Tool)

data Effect : Set where
  observe append change : Effect

record Profile : Set where
  constructor profile
  field
    effect : Effect
    external : Bool

classify : Tool → Profile
classify C.insertBelief = profile append true
classify C.deleteBelief = profile change false
classify C.deleteProject = profile change false
classify C.deletePattern = profile change false
classify C.insertPattern = profile append false
classify C.recordSupport = profile append false
classify C.recordCause = profile append false
classify C.recordDefeat = profile change false
classify C.recordContradiction = profile append false
classify C.getBelief = profile observe false
classify C.listBeliefs = profile observe false
classify C.listPatterns = profile observe false
classify C.getContradictions = profile observe false
classify C.decayAll = profile change false
classify C.sweepExpiredDefeated = profile change false
classify C.queryRelevant = profile observe true
classify C.addEvidence = profile change false
classify C.getEvidence = profile observe false
classify C.propagateFrom = profile change false
classify C.queryIntervention = profile observe false
classify C.loadDocument = profile change true
classify C.queryDocument = profile observe true
classify C.clearDocument = profile change true
classify C.getLearningReview = profile observe false
classify C.learningCapabilities = profile observe false
classify C.getLessonAssessment = profile observe false
classify C.lessonAssessmentHistory = profile observe false
classify C.explainBelief = profile observe false
classify C.recordExperience = profile change false
classify C.pendingExperiences = profile observe false
classify C.reviewExperience = profile change true
classify C.getExperience = profile observe false
classify C.experienceHistory = profile observe false
classify C.queryLearningContext = profile observe true

```

Only observation is read-only. An addition may create duplicates but leaves
existing entries intact. Destructive means that existing state can change or
disappear. Repeatability refers to further effects with the same arguments,
even if the response differs. For reads the two write hints are immaterial.

```agda
record Hints : Set where
  constructor hints
  field
    readOnlyHint destructiveHint idempotentHint openWorldHint : Bool

open Hints

encode : Profile → Hints
encode (profile observe x) = hints true false true x
encode (profile append  x) = hints false false false x
encode (profile change  x) = hints false true false x

annotations : Tool → Hints
annotations t = encode (classify t)

external-preserved : ∀ t → openWorldHint (annotations t) ≡ Profile.external (classify t)
external-preserved t with classify t
... | profile observe x = refl
... | profile append x = refl
... | profile change x = refl

read-only-exact : ∀ t → readOnlyHint (annotations t) ≡ true → Profile.effect (classify t) ≡ observe
read-only-exact t with classify t
... | profile observe x = λ _ → refl
... | profile append x = λ ()
... | profile change x = λ ()

change-warns : ∀ t → Profile.effect (classify t) ≡ change →
  destructiveHint (annotations t) ≡ true
change-warns t with classify t
... | profile observe x = λ ()
... | profile append x = λ ()
... | profile change x = λ _ → refl

```
