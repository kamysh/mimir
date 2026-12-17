# Which operations are available to an agent?

Each advertised name identifies a specific application operation. A new spelling
must have an explicit mapping before it can be dispatched.

Decide what the caller is trying to do before choosing a transport. Every entry
point must route that request through the same application rules. Results must
distinguish a successful change, a successful read, a correctable refusal and a
failure to complete. Returning a result in a different format cannot change the
authority of the operation.

**Example.** A person asks to remove a belief by its identifier. A second client
submits the same request after the belief is gone. Both clients must observe the
same deletion policy even if one prints text and the other receives a structured
result.

**Tradeoffs.** Separate implementations could tailor each operation to its client
and avoid translation. They could also disagree about scope or let one caller
bypass validation. A shared decision costs an explicit translation at each
boundary and keeps the safeguards consistent.

## Formal specification

```agda
{-# OPTIONS --safe #-}
module Mimir.ToolCatalog where

open import Data.String using (String)

-- Public operation universe. Argument validation and operation semantics are
-- separate obligations; enumerating a tool does not prove its behavior.
data Tool : Set where
  insertBelief deleteBelief deleteProject deletePattern insertPattern : Tool
  recordSupport recordCause recordDefeat recordContradiction : Tool
  getBelief listBeliefs listPatterns getContradictions : Tool
  decayAll sweepExpiredDefeated queryRelevant : Tool
  addEvidence getEvidence propagateFrom queryIntervention : Tool
  loadDocument queryDocument clearDocument : Tool
  getLearningReview learningCapabilities getLessonAssessment : Tool
  lessonAssessmentHistory explainBelief recordExperience : Tool
  pendingExperiences reviewExperience getExperience experienceHistory : Tool
  queryLearningContext : Tool

wireName : Tool → String
wireName insertBelief = "insert_belief"
wireName deleteBelief = "delete_belief"
wireName deleteProject = "delete_project"
wireName deletePattern = "delete_pattern"
wireName insertPattern = "insert_pattern"
wireName recordSupport = "record_support"
wireName recordCause = "record_cause"
wireName recordDefeat = "record_defeat"
wireName recordContradiction = "record_contradiction"
wireName getBelief = "get_belief"
wireName listBeliefs = "list_beliefs"
wireName listPatterns = "list_patterns"
wireName getContradictions = "get_contradictions"
wireName decayAll = "decay_all"
wireName sweepExpiredDefeated = "sweep_expired_defeated"
wireName queryRelevant = "query_relevant"
wireName addEvidence = "add_evidence"
wireName getEvidence = "get_evidence"
wireName propagateFrom = "propagate_from"
wireName queryIntervention = "query_intervention"
wireName loadDocument = "load_document"
wireName queryDocument = "query_document"
wireName clearDocument = "clear_document"
wireName getLearningReview = "get_learning_review"
wireName learningCapabilities = "learning_capabilities"
wireName getLessonAssessment = "get_lesson_assessment"
wireName lessonAssessmentHistory = "lesson_assessment_history"
wireName explainBelief = "explain_belief"
wireName recordExperience = "record_experience"
wireName pendingExperiences = "pending_experiences"
wireName reviewExperience = "review_experience"
wireName getExperience = "get_experience"
wireName experienceHistory = "experience_history"
wireName queryLearningContext = "query_learning_context"
```
