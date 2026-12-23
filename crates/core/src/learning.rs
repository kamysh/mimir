//! Outcome evidence is distinct from an agent's asserted belief confidence.
//! Reviews interpret observations; success alone never proves a belief true.
use crate::graph::{Belief, EdgeType, Pattern};
use anyhow::{ensure, Result};
use serde::{Deserialize, Serialize};
use uuid::Uuid;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Outcome {
    Success,
    Failure,
    Unknown,
}
/// A direct MCP belief must come from a source independent of a queued
/// experience. Incident-derived conclusions belong to review candidates.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IndependentBasis {
    UserInstruction,
    Document,
}

impl IndependentBasis {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::UserInstruction => "user_instruction",
            Self::Document => "document",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IndependentProvenance {
    pub basis: IndependentBasis,
    pub reference: String,
}

impl IndependentProvenance {
    pub fn validate(&self) -> Result<()> {
        ensure!(
            !self.reference.trim().is_empty() && self.reference == self.reference.trim(),
            "independent provenance needs a trimmed reference"
        );
        Ok(())
    }
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Experience<Identity = Uuid> {
    pub id: Identity,
    pub project: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proposal: Option<Box<crate::proposal::Proposal>>,
    pub context: String,
    pub action: String,
    pub outcome: Outcome,
    pub evidence: Vec<String>,
    #[serde(default)]
    pub belief_ids: Vec<Uuid>,
    pub pattern_id: Option<Uuid>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub learning_items: Vec<crate::assessment::LearningItem>,
}
pub type NewExperience = Experience<()>;

impl<Identity> Experience<Identity> {
    pub fn with_identity<Assigned>(self, id: Assigned) -> Experience<Assigned> {
        Experience {
            id,
            project: self.project,
            proposal: self.proposal,
            context: self.context,
            action: self.action,
            outcome: self.outcome,
            evidence: self.evidence,
            belief_ids: self.belief_ids,
            pattern_id: self.pattern_id,
            learning_items: self.learning_items,
        }
    }

    pub fn validate(&self) -> Result<()> {
        use crate::validation::{Code, Refusal, Segment};
        let refuse = |field: &str, code, message| {
            Refusal::invalid(
                code,
                vec![
                    Segment::Key("experience".into()),
                    Segment::Key(field.into()),
                ],
                message,
            )
        };
        if let Some(proposal) = &self.proposal {
            let projected = proposal.as_ref().clone().into_experience(())?;
            ensure!(
                self.project == projected.project
                    && self.context == projected.context
                    && self.action == projected.action
                    && self.outcome == projected.outcome
                    && self.belief_ids == projected.belief_ids
                    && self.pattern_id == projected.pattern_id
                    && self.evidence == projected.evidence
                    && self.learning_items.is_empty(),
                "Stored experience must describe the submitted proposal"
            );
        }
        crate::assessment::validate_items(&self.learning_items)?;
        for (field, value) in [
            ("project", &self.project),
            ("context", &self.context),
            ("action", &self.action),
        ] {
            if value.trim().is_empty() {
                return Err(refuse(
                    field,
                    Code::EmptyText,
                    "Supply nonblank text for this field.",
                )
                .into());
            }
        }
        if !self.evidence.iter().any(|e| !e.trim().is_empty()) {
            return Err(refuse(
                "evidence",
                Code::MissingEvidence,
                "Include at least one nonblank observation.",
            )
            .into());
        }
        Ok(())
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    Support,
    Defeat,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Feedback {
    pub belief_id: Uuid,
    pub verdict: Verdict,
    pub weight: f64,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LearningLink {
    pub from_id: Uuid,
    pub to_id: Uuid,
    pub relation: EdgeType,
    pub weight: f64,
}

fn experiential_memory() -> crate::graph::MemoryType {
    crate::graph::MemoryType::Experiential
}

/// A candidate key is stable within one experience. The server owns its UUID.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Candidate {
    Belief {
        key: String,
        content: String,
        #[serde(default = "experiential_memory")]
        memory_type: crate::graph::MemoryType,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        supporting_passage_id: Option<Uuid>,
    },
    Pattern {
        key: String,
        situation: String,
        approach: String,
    },
}

impl Candidate {
    pub fn key(&self) -> &str {
        match self {
            Self::Belief { key, .. } | Self::Pattern { key, .. } => key,
        }
    }

    pub fn kind(&self) -> &'static str {
        match self {
            Self::Belief { .. } => "belief",
            Self::Pattern { .. } => "pattern",
        }
    }

    fn validate(&self, index: usize) -> Result<()> {
        use crate::validation::{Code, Refusal, Segment};
        let path = |field: &str| {
            vec![
                Segment::Key("review".into()),
                Segment::Key("candidates".into()),
                Segment::Index(index),
                Segment::Key(field.into()),
            ]
        };
        let key = self.key();
        review_text(key, path("key"))?;
        if key != key.trim() {
            return Err(Refusal::invalid(
                Code::MalformedInput,
                path("key"),
                "reference must be trimmed",
            )
            .into());
        }
        match self {
            Self::Belief {
                content,
                memory_type,
                ..
            } => {
                review_text(content, path("content"))?;
                if *memory_type == crate::graph::MemoryType::Working {
                    return Err(Refusal::invalid(
                        Code::UnsupportedCombination,
                        path("memory_type"),
                        "working memory cannot be a review candidate",
                    )
                    .into());
                }
            }
            Self::Pattern {
                situation,
                approach,
                ..
            } => {
                review_text(situation, path("situation"))?;
                review_text(approach, path("approach"))?;
            }
        }
        Ok(())
    }
}

fn review_text(text: &str, path: Vec<crate::validation::Segment>) -> Result<()> {
    use crate::validation::{Code, Refusal};
    if text.trim().is_empty() {
        return Err(Refusal::invalid(
            Code::EmptyText,
            path,
            "text must contain a non-whitespace character",
        )
        .into());
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum BeliefTarget {
    Existing { belief_id: Uuid },
    Candidate { candidate_key: String },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CandidateFeedback {
    pub target: BeliefTarget,
    pub verdict: Verdict,
    pub weight: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CandidateLink {
    pub from: BeliefTarget,
    pub to: BeliefTarget,
    pub relation: EdgeType,
    pub weight: f64,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Review {
    pub experience_id: Uuid,
    pub experience_revision: i64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decision: Option<crate::proposal::Decision>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evidence_index: Option<usize>,
    pub reviewer: String,
    pub rationale: String,
    #[serde(default)]
    pub feedback: Vec<Feedback>,
    #[serde(default)]
    pub links: Vec<LearningLink>,
    /// Explicit retirement, separate from probabilistic counter-evidence.
    /// Correct a review with an empty list to restore a mistakenly retired belief.
    #[serde(default)]
    pub superseded_beliefs: Vec<Uuid>,
    #[serde(default)]
    pub candidates: Vec<Candidate>,
    #[serde(default)]
    pub candidate_feedback: Vec<CandidateFeedback>,
    #[serde(default)]
    pub candidate_links: Vec<CandidateLink>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assessments: Vec<crate::assessment::Assessment>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extracted_items: Vec<crate::assessment::LearningItem>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unresolved_items: Vec<usize>,
}
impl Review {
    /// Reinforcement retains the cited outcome without adding a graph node.
    pub fn has_learning(&self) -> bool {
        self.decision == Some(crate::proposal::Decision::Reinforce)
            || !self.assessments.is_empty()
            || !self.extracted_items.is_empty()
            || !self.feedback.is_empty()
            || !self.links.is_empty()
            || !self.superseded_beliefs.is_empty()
            || !self.candidates.is_empty()
            || !self.candidate_feedback.is_empty()
            || !self.candidate_links.is_empty()
    }

    /// Use the same gate before dispatch and on the canonical, locked source.
    pub fn validate_recorded_evidence(&self, source: &Experience) -> Result<()> {
        use crate::validation::{Code, Refusal, Segment};
        self.check_decision(source)?;
        if source.pattern_id.is_some()
            && self.decision == Some(crate::proposal::Decision::Accept)
            && self
                .candidates
                .iter()
                .any(|c| matches!(c, Candidate::Pattern { .. }))
        {
            return Err(Refusal::invalid(
                Code::UnsupportedCombination,
                vec![Segment::Key("review".into()), Segment::Key("decision".into())],
                "This proposal reports use of an existing procedure. For independent evidence choose reinforce with evidence_index and omit candidates.",
            ).into());
        }
        let changes = self.decision == Some(crate::proposal::Decision::Reinforce)
            || !self.feedback.is_empty()
            || !self.links.is_empty()
            || !self.superseded_beliefs.is_empty()
            || !self.candidates.is_empty()
            || !self.candidate_feedback.is_empty()
            || !self.candidate_links.is_empty();
        if changes && !source.evidence.iter().any(|e| !e.trim().is_empty()) {
            return Err(Refusal::invalid(Code::MissingEvidence,vec![Segment::Key("review".into())],
              "Learning changes require recorded evidence. Omit unsupported changes and explain the available observations in rationale.").into());
        }
        Ok(())
    }

    pub fn validate(&self) -> Result<()> {
        use crate::validation::{Code, Refusal, Segment};
        let path = |field: &str| vec![Segment::Key("review".into()), Segment::Key(field.into())];
        if self.experience_revision <= 0 {
            return Err(Refusal::invalid(
                Code::StaleRevision,
                path("experience_revision"),
                "experience revision must be positive",
            )
            .into());
        }
        review_text(&self.reviewer, path("reviewer"))?;
        review_text(&self.rationale, path("rationale"))?;
        for (index, candidate) in self.candidates.iter().enumerate() {
            candidate.validate(index)?;
        }
        crate::assessment::validate_items(&self.extracted_items)?;
        let mut candidate_keys = std::collections::HashSet::new();
        for candidate in &self.candidates {
            ensure!(
                candidate_keys.insert(candidate.key()),
                "duplicate candidate key"
            );
        }
        let belief_candidates: std::collections::HashSet<&str> = self
            .candidates
            .iter()
            .filter_map(|candidate| match candidate {
                Candidate::Belief { key, .. } => Some(key.as_str()),
                Candidate::Pattern { .. } => None,
            })
            .collect();
        let validate_target =
            |target: &BeliefTarget, field: &str, index: usize, target_field: &str| -> Result<()> {
                if let BeliefTarget::Candidate { candidate_key } = target {
                    if !belief_candidates.contains(candidate_key.as_str()) {
                        return Err(Refusal::undeclared_candidate(
                            vec![
                                Segment::Key("review".into()),
                                Segment::Key(field.into()),
                                Segment::Index(index),
                                Segment::Key(target_field.into()),
                                Segment::Key("candidate_key".into()),
                            ],
                            candidate_key,
                        )
                        .into());
                    }
                }
                Ok(())
            };
        for (index, feedback) in self.candidate_feedback.iter().enumerate() {
            crate::graph::Probability::new(feedback.weight)?;
            validate_target(&feedback.target, "candidate_feedback", index, "target")?;
        }
        let mut assessment_keys = std::collections::HashSet::new();
        for (index, assessment) in self.assessments.iter().enumerate() {
            assessment.validate()?;
            validate_target(&assessment.target, "assessments", index, "target")?;
            ensure!(
                assessment_keys.insert((
                    serde_json::to_string(&assessment.target)?,
                    &assessment.scope,
                    &assessment.rubric
                )),
                "duplicate incident assessment"
            );
            ensure!(
                !self
                    .candidate_feedback
                    .iter()
                    .any(|f| f.target == assessment.target),
                "typed and legacy feedback overlap"
            );
            if let BeliefTarget::Existing { belief_id } = assessment.target {
                ensure!(
                    !self.feedback.iter().any(|f| f.belief_id == belief_id)
                        && !self
                            .links
                            .iter()
                            .any(|l| l.to_id == belief_id || l.from_id == belief_id),
                    "typed and legacy evidence overlap"
                );
            }
            ensure!(
                !self
                    .candidate_links
                    .iter()
                    .any(|l| l.from == assessment.target || l.to == assessment.target),
                "typed and legacy evidence overlap"
            );
        }
        for (index, link) in self.candidate_links.iter().enumerate() {
            crate::graph::Probability::new(link.weight)?;
            validate_target(&link.from, "candidate_links", index, "from")?;
            validate_target(&link.to, "candidate_links", index, "to")?;
        }
        let mut link_keys = std::collections::HashSet::new();
        for link in &self.links {
            crate::graph::Probability::new(link.weight)?;
            ensure!(link.from_id != link.to_id, "self links are not permitted");
            let (a, b) = if link.relation == EdgeType::Contradicts && link.from_id > link.to_id {
                (link.to_id, link.from_id)
            } else {
                (link.from_id, link.to_id)
            };
            ensure!(
                link_keys.insert((a, b, link.relation.as_str())),
                "duplicate relationship"
            );
        }
        let mut seen = std::collections::HashSet::new();
        for f in &self.feedback {
            crate::graph::Probability::new(f.weight)?;
            ensure!(
                seen.insert(f.belief_id),
                "one assessment per belief per experience"
            );
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExperienceState {
    pub experience: Experience,
    pub revision: i64,
    pub review_revision: i64,
    pub reviewed_revision: i64,
    /// Resolved identities for candidates declared by the active review.
    #[serde(default, skip_serializing_if = "std::collections::HashMap::is_empty")]
    pub candidate_ids: std::collections::HashMap<String, Uuid>,
    /// PostgreSQL-assigned identities for experience-local learning item keys.
    #[serde(default, skip_serializing_if = "std::collections::HashMap::is_empty")]
    pub item_ids: std::collections::HashMap<String, Uuid>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CandidateProvenance {
    pub experience_id: Uuid,
    pub candidate_key: String,
    pub kind: String,
    pub active: bool,
    pub retired: bool,
}
#[derive(Debug, Clone, Serialize)]
pub struct PatternResult {
    pub pattern: Pattern,
    pub successes: usize,
    pub failures: usize,
    pub unknown: usize,
    /// Beta(1,1) with one observation per distinct experience, not asserted rate.
    pub observed_success_probability: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub candidate_provenance: Option<CandidateProvenance>,
}
#[derive(Debug, Serialize)]
pub struct LearningContext {
    pub beliefs: Vec<Belief>,
    /// Whether semantic (vector) retrieval ran for the belief search; a
    /// lexical/graph result obtained without it is degraded, not complete.
    pub semantic_search: crate::SemanticSearchStatus,
    pub patterns: Vec<PatternResult>,
    pub assessments: Vec<serde_json::Value>,
    pub assessments_truncated: bool,
}

pub(crate) fn check_review_source(submitted: i64, current: i64) -> Result<()> {
    use crate::validation::{Code, Refusal, Segment};
    if submitted != current {
        return Err(Refusal::invalid(
            Code::StaleRevision,
            vec![Segment::Key("review".into()), Segment::Key("experience_revision".into())],
            "Stale review: the experience has changed. Read get_experience and reassess the review against the current evidence before resubmitting.",
        ).into());
    }
    Ok(())
}

pub(crate) fn check_review_revision(expected: i64, current: i64) -> Result<()> {
    use crate::validation::{Code, Refusal, Segment};
    if expected != current {
        return Err(Refusal::invalid(
            Code::StaleRevision,
            vec![Segment::Key("expected_review_revision".into())],
            format!("Stale review revision: current is {current}. Call get_learning_review, reconcile your intended changes with the current review, and resubmit."),
        ).into());
    }
    Ok(())
}

pub fn validate_context_project(project: &str) -> Result<()> {
    use crate::validation::{Code, Refusal, Segment};
    if project.trim().is_empty() {
        return Err(Refusal::invalid(
            Code::EmptyText,
            vec![Segment::Key("project".into())],
            "Choose a nonblank project for the experiences to search and resubmit.",
        )
        .into());
    }
    Ok(())
}

impl crate::MimirService {
    pub async fn lesson_assessment(
        &self,
        project: &str,
        belief_id: Uuid,
        scope: &str,
        rubric: &str,
    ) -> Result<serde_json::Value> {
        self.store
            .lesson_assessment(project, belief_id, scope, rubric)
            .await
    }
    pub async fn lesson_assessment_history(
        &self,
        project: &str,
        belief_id: Uuid,
        scope: &str,
        rubric: &str,
        offset: usize,
        limit: Option<usize>,
    ) -> Result<serde_json::Value> {
        self.store
            .lesson_assessment_history(project, belief_id, scope, rubric, offset, limit)
            .await
    }
    pub async fn record_experience(
        &self,
        experience: &Experience,
        expected_revision: i64,
    ) -> Result<ExperienceState> {
        self.store
            .record_experience(experience, expected_revision)
            .await
    }
    pub async fn create_experience(&self, experience: &NewExperience) -> Result<ExperienceState> {
        self.store.create_experience(experience).await
    }

    pub async fn review_experience(
        &self,
        review: &Review,
        expected_review_revision: i64,
    ) -> Result<ExperienceState> {
        self.review_supported_experience(review, expected_review_revision)
            .await
    }
    /// Prepare new belief material before committing the complete review.
    /// Preparation is disposable; a failure leaves the original review pending.
    pub async fn review_supported_experience(
        &self,
        review: &Review,
        expected_review_revision: i64,
    ) -> Result<ExperienceState> {
        review
            .validate()
            .map_err(crate::validation::Refusal::validation)?;
        let current = self
            .store
            .get_experience(review.experience_id)
            .await?
            .ok_or_else(|| {
                anyhow::anyhow!("Experience not found; check its id before resubmitting.")
            })?;
        check_review_source(review.experience_revision, current.revision)?;
        review.check_decision(&current.experience)?;
        let existing = self
            .store
            .existing_belief_candidates(review.experience_id)
            .await?;
        let mut materials = std::collections::HashMap::new();
        for (index, candidate) in review.candidates.iter().enumerate() {
            if let Candidate::Belief {
                key,
                content,
                supporting_passage_id,
                ..
            } = candidate
            {
                if let Some(id) = existing.get(key) {
                    if !self.store.current_receipt(*id, content).await? {
                        let provider = self.embeddings.as_ref().ok_or_else(|| {
                            anyhow::anyhow!("Cannot repair a registered belief without an encoder")
                        })?;
                        let mut reply = provider.embed(std::slice::from_ref(content)).await?;
                        ensure!(
                            reply.len() == 1 && crate::usable_cosine_vector(&reply[0]),
                            "Invalid replacement embedding"
                        );
                        materials.insert(key.clone(), (None, reply.remove(0)));
                    }
                    continue;
                }
                // An already committed review cannot contain a new belief.
                // Leave replay and final revision validation to the transaction.
                check_review_revision(expected_review_revision, current.review_revision)?;
                let passage_id = supporting_passage_id.ok_or_else(|| crate::validation::Refusal::invalid(
                    crate::validation::Code::MissingEvidence,
                    vec![crate::validation::Segment::Key("review".into()), crate::validation::Segment::Key("candidates".into()), crate::validation::Segment::Index(index), crate::validation::Segment::Key("supporting_passage_id".into())],
                    format!("New belief '{key}' needs supporting_passage_id: the existing UUID of an indexed supporting passage. Use query_document, read the passage, and resubmit with its id. If none supports the belief, ask the user; no review changes were saved.")))?;
                let passage = self.store.get_chunk_by_id(passage_id).await?
                    .ok_or_else(|| anyhow::anyhow!("The supporting passage for '{key}' is no longer indexed. Use query_document to select a current passage and resubmit; no review changes were saved."))?;
                ensure!(passage.project.as_deref().is_none_or(|project| project == current.experience.project),
                    "The supporting passage for '{key}' belongs to another project. Select a passage in this project; no review changes were saved.");
                let embedder = self.embeddings.as_ref().ok_or_else(|| anyhow::anyhow!(
                    "New belief '{key}' requires an embedding. Ask the user to configure an embedding provider before resubmitting; no review changes were saved."))?;
                let mut vectors = embedder.embed(std::slice::from_ref(content)).await
                    .map_err(|error| error.context("Review embedding preparation failed. No review changes were saved; explain the cause to the user, correct it and restart the request."))?;
                ensure!(vectors.len() == 1, "The embedding provider returned the wrong number of vectors. No review changes were saved; correct the provider before resubmitting.");
                materials.insert(key.clone(), (Some(passage_id), vectors.remove(0)));
            }
        }
        self.store
            .review_supported_experience(review, expected_review_revision, &materials)
            .await
    }
    pub async fn get_experience(&self, id: Uuid) -> Result<Option<ExperienceState>> {
        self.store.get_experience(id).await
    }
    pub async fn learning_review(&self, id: Uuid) -> Result<serde_json::Value> {
        self.store.learning_review(id).await
    }
    pub async fn experience_history(&self, id: Uuid) -> Result<serde_json::Value> {
        self.store.experience_history(id).await
    }
    pub async fn pending_experiences(
        &self,
        project: Option<&str>,
        limit: usize,
    ) -> Result<Vec<ExperienceState>> {
        self.store.list_experiences(project, true, limit).await
    }
    pub async fn pending_experiences_excluding(
        &self,
        project: Option<&str>,
        limit: usize,
        excluded: &[Uuid],
    ) -> Result<Vec<ExperienceState>> {
        self.store
            .list_experiences_excluding(project, true, limit, excluded)
            .await
    }

    pub async fn select_pending_experiences(
        &self,
        project: Option<&str>,
        count: Option<usize>,
        excluded: &[Uuid],
    ) -> Result<Vec<ExperienceState>> {
        self.store
            .select_experiences(project, true, count, excluded)
            .await
    }
    pub async fn add_pattern_in_project(
        &self,
        situation: &str,
        approach: &str,
        success_rate: f64,
        project: Option<&str>,
    ) -> Result<Pattern> {
        let mut pattern = Pattern::new(situation.into(), approach.into(), success_rate)?;
        pattern.project = project.map(str::to_owned);
        self.store.insert_pattern(&pattern).await
    }
    /// Retrieve relevant procedures with observed results alongside beliefs.
    /// Relevance comes first; outcome estimates break ties between equally
    /// relevant procedures. A retrieval never counts as a successful use.
    /// An omitted count selects all matching patterns and beliefs.
    pub async fn query_learning_context(
        &self,
        context: &str,
        project: &str,
        limit: Option<usize>,
    ) -> Result<LearningContext> {
        use crate::validation::{Code, Refusal, Segment};
        validate_context_project(project)?;
        if limit == Some(0) {
            return Err(Refusal::invalid(
                Code::InvalidNumber,
                vec![Segment::Key("limit".into())],
                "Supply a positive count or omit the field to return all matches.",
            )
            .into());
        }
        self.with_retrieval(context, Some(project), async |client, rows| {
            let report = self
                .rank_snapshot(
                    client,
                    context,
                    limit.unwrap_or_default(),
                    Some(project),
                    None,
                    rows,
                )
                .await?;
            let beliefs = report.beliefs;
            let terms: std::collections::HashSet<_> = context
                .split(|c: char| !c.is_alphanumeric())
                .filter(|t| !t.is_empty())
                .map(str::to_lowercase)
                .collect();
            let mut matches = Vec::new();
            for pattern in self
                .store
                .list_patterns_by_project_on(client, project)
                .await?
            {
                let tokens: std::collections::HashSet<_> = pattern
                    .situation
                    .split(|c: char| !c.is_alphanumeric())
                    .filter(|t| !t.is_empty())
                    .map(str::to_lowercase)
                    .collect();
                let hits = terms.intersection(&tokens).count();
                if hits > 0 {
                    matches.push((hits, pattern));
                }
            }
            let ids: Vec<_> = matches.iter().map(|(_, pattern)| pattern.id).collect();
            let evidence = self
                .store
                .pattern_evidence_on(client, &ids, project)
                .await?;
            // Exact ties retain the graph encounter order, independent of SQL group order.
            let mut ranked: Vec<_> = matches
                .into_iter()
                .map(|(hits, pattern)| (hits, evidence.observe(pattern)))
                .collect();
            ranked.sort_by(|(a, x), (b, y)| {
                b.cmp(a).then_with(|| {
                    y.observed_success_probability
                        .total_cmp(&x.observed_success_probability)
                })
            });
            let (assessments, assessments_truncated) = self
                .store
                .assessments_for_beliefs_on(
                    client,
                    project,
                    &beliefs.iter().map(|b| b.id).collect::<Vec<_>>(),
                )
                .await?;
            if let Some(limit) = limit {
                ranked.truncate(limit);
            }
            let patterns = ranked.into_iter().map(|(_, result)| result).collect();
            Ok(LearningContext {
                beliefs,
                semantic_search: report.semantic_search,
                patterns,
                assessments,
                assessments_truncated,
            })
        })
        .await
    }
}

impl crate::MimirService {
    /// Exposes both the existing reasoning graph and the active observations
    /// behind learned evidence. The review page links to immutable history.
    pub async fn explain_belief(
        &self,
        id: Uuid,
        offset: usize,
        limit: Option<usize>,
    ) -> Result<serde_json::Value> {
        self.store.belief_explanation(id, offset, limit).await
    }
}

#[cfg(test)]
mod review_validation_tests {
    use super::*;

    #[test]
    fn candidate_references_require_belief_declarations_in_the_same_review() {
        let mut review = Review {
            experience_id: Uuid::new_v4(),
            experience_revision: 1,
            reviewer: "judge".into(),
            rationale: "review evidence".into(),
            feedback: vec![],
            links: vec![],
            superseded_beliefs: vec![],
            candidates: vec![],
            candidate_feedback: vec![CandidateFeedback {
                target: BeliefTarget::Candidate {
                    candidate_key: "claim".into(),
                },
                verdict: Verdict::Support,
                weight: 0.8,
            }],
            candidate_links: vec![],
            assessments: vec![],
            extracted_items: vec![],
            decision: None,
            evidence_index: None,
            unresolved_items: vec![],
        };
        let undeclared = "candidate belief reference must be declared in this review";
        assert!(review
            .validate()
            .unwrap_err()
            .to_string()
            .contains(undeclared));

        review.candidates.push(Candidate::Pattern {
            key: "claim".into(),
            situation: "situation".into(),
            approach: "approach".into(),
        });
        assert!(review
            .validate()
            .unwrap_err()
            .to_string()
            .contains(undeclared));

        review.candidates[0] = Candidate::Belief {
            key: "claim".into(),
            content: "supported claim".into(),
            memory_type: crate::graph::MemoryType::Experiential,
            supporting_passage_id: None,
        };
        review.validate().unwrap();

        review.candidate_feedback.clear();
        review.candidate_links.push(CandidateLink {
            from: BeliefTarget::Existing {
                belief_id: Uuid::new_v4(),
            },
            to: BeliefTarget::Candidate {
                candidate_key: "missing".into(),
            },
            relation: EdgeType::Supports,
            weight: 0.7,
        });
        assert!(review
            .validate()
            .unwrap_err()
            .to_string()
            .contains(undeclared));
        review.candidate_links[0].to = BeliefTarget::Candidate {
            candidate_key: "claim".into(),
        };
        review.validate().unwrap();
    }
}
