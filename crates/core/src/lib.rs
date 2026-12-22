pub mod assessment;
pub mod catalogue;
pub mod config;
pub mod db;
pub mod documents;
pub mod embed;
pub mod graph;
pub mod inference;
pub mod item_review;
pub mod json_input;
pub mod judge_coordination;
pub mod learning;
mod password;
pub mod proposal;
pub mod store;
mod tls;
pub mod validation;

use anyhow::{Context, Result};
use uuid::Uuid;

use config::Config;
use documents::{parse_markdown, QueryResult};
use embed::{make_backend, EmbeddingProvider};
use graph::{Belief, EdgeType, MemoryType, Pattern, Probability};
use inference::InferenceEngine;
use store::AgeStore;

fn usable_cosine_vector(vector: &[f32]) -> bool {
    vector.iter().all(|value| value.is_finite()) && vector.iter().any(|value| *value != 0.0)
}

/// RetrievalProtocol.Batch. Walk every link at most once, but preserve the
/// UUID order of each seed's closure because stable ranking uses that order.
fn unscoped_descendants(
    seeds: &[Uuid],
    mut links: std::collections::HashMap<Uuid, Vec<Uuid>>,
) -> Vec<Uuid> {
    let mut seen: std::collections::HashSet<_> = seeds.iter().copied().collect();
    let mut result = Vec::new();
    let mut pending = Vec::new();
    for &seed in seeds {
        let start = result.len();
        pending.push(seed);
        while let Some(id) = pending.pop() {
            // Removing a node's outgoing links marks it expanded. A later
            // seed may be on this path even though it is already in seen.
            if let Some(children) = links.remove(&id) {
                for child in children {
                    if seen.insert(child) {
                        result.push(child);
                    }
                    if links.contains_key(&child) {
                        pending.push(child);
                    }
                }
            }
        }
        result[start..].sort_unstable();
    }
    result
}

/// Weighted Reciprocal Rank Fusion. Each ranked list contributes
/// `weight / (K + rank)` (0-based rank, K = 60) to every id it contains; the
/// per-id contributions sum. Score-agnostic (ranks only), so lists on
/// incompatible scales — cosine, token-overlap, probability — fuse cleanly, and
/// the weights set each signal's relative pull. Used by `query_relevant` to
/// combine positions in binary64 even when the embedding components are binary32.
fn weighted_rrf(lists: &[(&[Uuid], f64)]) -> std::collections::HashMap<Uuid, f64> {
    const K: f64 = 60.0;
    let mut scores: std::collections::HashMap<Uuid, f64> = std::collections::HashMap::new();
    for (list, weight) in lists {
        for (rank, id) in list.iter().enumerate() {
            *scores.entry(*id).or_insert(0.0) += weight / (K + rank as f64);
        }
    }
    scores
}

/// Drop the source-mean column from `get_incoming_edges` rows, yielding the
/// `(from, to, EdgeType, weight)` edge tuples the inference engine consumes.
fn strip_source_means(
    incoming: &[(Uuid, Uuid, EdgeType, Probability, f64)],
) -> Vec<(Uuid, Uuid, EdgeType, Probability)> {
    incoming
        .iter()
        .map(|&(from, to, et, w, _mean)| (from, to, et, w))
        .collect()
}

/// Build the external-source-mean map from `get_incoming_edges` rows: every edge
/// source NOT in the active set `ids` maps to its stored mean (carried inline by
/// the edge query, so no per-source follow-up query is needed).
fn external_means_from(
    incoming: &[(Uuid, Uuid, EdgeType, Probability, f64)],
    ids: &[Uuid],
) -> std::collections::HashMap<Uuid, f64> {
    let in_set: std::collections::HashSet<Uuid> = ids.iter().copied().collect();
    let mut ext = std::collections::HashMap::new();
    for &(from, _to, _et, _w, source_mean) in incoming {
        if !in_set.contains(&from) {
            ext.entry(from).or_insert(source_mean);
        }
    }
    ext
}

pub struct MimirStats {
    pub beliefs: usize,
    pub patterns: usize,
    pub supports: usize,
    pub defeats: usize,
    pub causes: usize,
    /// Raw directed-edge count.  CONTRADICTS is stored bidirectionally,
    /// so logical pairs = contradicts / 2.
    pub contradicts: usize,
}

/// A grounding passage: the document chunk backing a belief, with its strength.
#[derive(Debug, Clone)]
pub struct EvidenceRef {
    pub chunk_id: Uuid,
    pub document_path: String,
    pub section_path: Vec<String>,
    /// The chunk's content, trimmed.
    pub snippet: String,
    pub weight: f64,
}

/// A belief together with the document passages that ground it (Phase 4 C-core).
#[derive(Debug, Clone)]
pub struct GroundedBelief {
    pub belief: Belief,
    pub evidence: Vec<EvidenceRef>,
}

/// Why semantic (vector) retrieval did not run for a query. Mirrors
/// `UnavailableCause` in the specification (Mimir/RetrievalProtocol.lagda.md); the
/// cause must survive lexical/graph degradation into the public report.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SemanticUnavailableCause {
    NotConfigured,
    UnsupportedContent,
    ProviderFailure,
    InvalidProviderReply,
    MissingIndex,
}

/// Whether semantic retrieval ran, and when it did not, why. A lexical/graph
/// result obtained without it is degraded, not a completed search. Mirrors
/// `SemanticStatus` in the specification; serialized to match `semanticSearch`
/// in Mimir/ApplicationOutput.agda.
#[derive(Debug, Clone, PartialEq, serde::Serialize)]
#[serde(tag = "status")]
pub enum SemanticSearchStatus {
    #[serde(rename = "performed")]
    Performed,
    #[serde(rename = "degraded")]
    Degraded,
    #[serde(rename = "not_needed")]
    NotNeeded { reason: String },
    #[serde(rename = "unavailable")]
    NotAvailable {
        cause: SemanticUnavailableCause,
        reason: String,
        next_action: String,
    },
}

impl SemanticSearchStatus {
    fn coverage(scored: usize, eligible: usize) -> Self {
        match scored {
            0 => Self::NotAvailable {
                cause: SemanticUnavailableCause::MissingIndex,
                reason: "No eligible belief has a current usable vector.".into(),
                next_action: "Check embedding service and repair progress.".into(),
            },
            n if n == eligible => Self::Performed,
            _ => Self::Degraded,
        }
    }

    /// No eligible stored beliefs: no retriever has anything to search.
    pub fn no_eligible_beliefs() -> Self {
        Self::NotNeeded {
            reason: "There are no eligible stored beliefs to search.".to_string(),
        }
    }

    /// No embedding provider is configured; lexical/graph legs still answer.
    pub fn not_configured() -> Self {
        Self::NotAvailable {
            cause: SemanticUnavailableCause::NotConfigured,
            reason: "Semantic search was not performed because no embedding provider is configured."
                .to_string(),
            next_action: "These results use lexical and graph retrieval. Configure an embedding provider if semantic search is required."
                .to_string(),
        }
    }

    /// The provider failed; lexical/graph legs still answer.
    pub fn provider_failure(error: &str) -> Self {
        Self::NotAvailable {
            cause: SemanticUnavailableCause::ProviderFailure,
            reason: format!(
                "Semantic search was not performed because the embedding provider failed: {error}"
            ),
            next_action: "These results use lexical and graph retrieval. Resolve the embedding provider failure before requesting semantic search again."
                .to_string(),
        }
    }

    /// The query contains no content that can be searched semantically.
    fn unsupported_query() -> Self {
        Self::NotAvailable {
            cause: SemanticUnavailableCause::UnsupportedContent,
            reason: "Semantic search is unavailable for a blank belief-search context.".to_string(),
            next_action: "Provide text describing the beliefs you want to find and resubmit."
                .to_string(),
        }
    }

    /// The provider's reply cannot be used for cosine search.
    pub fn invalid_provider_reply() -> Self {
        Self::NotAvailable {
            cause: SemanticUnavailableCause::InvalidProviderReply,
            reason: "Semantic search requires one finite, nonzero vector for the query. The embedding provider did not return one."
                .to_string(),
            next_action: "These results use lexical and graph retrieval. Resolve the embedding provider response before requesting semantic search again."
                .to_string(),
        }
    }
}

/// The retrieval report: the query context, the ranked beliefs, and whether
/// semantic search ran. Mirrors `Report` in the specification
/// (Mimir/RetrievalProtocol.lagda.md); serialized to match `retrievalReport` in
/// Mimir/ApplicationOutput.agda.
#[derive(Debug, Clone, serde::Serialize)]
pub struct RetrievalReport<T> {
    pub context: String,
    pub beliefs: Vec<T>,
    pub semantic_search: SemanticSearchStatus,
}

pub struct MimirService {
    store: AgeStore,
    inference: InferenceEngine,
    embeddings: Option<Box<dyn EmbeddingProvider>>,
    /// User-owned retention policy for the defeated-belief sweep. `None`
    /// means sweeping is paused until the user chooses a grace period.
    retirement_grace_hours: Option<f64>,
}

struct SearchEntry {
    id: Uuid,
    hits: usize,
    distance: Option<f64>,
    probability: Probability,
    memory_type: MemoryType,
}
impl SearchEntry {
    fn hits(content: &str, terms: &[&str]) -> usize {
        let lower = content.to_lowercase();
        terms.iter().filter(|term| lower.contains(**term)).count()
    }

    fn ranked(all: &[Self]) -> Vec<Uuid> {
        let mut pairs: Vec<_> = all
            .iter()
            .filter_map(|b| b.distance.map(|d| (d, b.id)))
            .collect();
        // PostgreSQL float ordering puts all NaNs last and treats signed zeros alike.
        pairs.sort_unstable_by(|(x, a), (y, b)| {
            x.partial_cmp(y)
                .unwrap_or_else(|| x.is_nan().cmp(&y.is_nan()))
                .then(a.cmp(b))
        });
        pairs.into_iter().map(|(_, id)| id).collect()
    }
}

struct SearchRows {
    beliefs: Vec<SearchEntry>,
    original: Option<Vec<Belief>>,
    embedding: EmbeddingReply,
    superseded: std::collections::HashSet<Uuid>,
}

type EmbeddingReply = Option<std::result::Result<Vec<Vec<f32>>, String>>;

impl MimirService {
    /// Supply the embedding implementation used by preparation and retrieval.
    pub fn with_embedding_provider(mut self, provider: Box<dyn EmbeddingProvider>) -> Self {
        self.embeddings = Some(provider);
        self
    }

    /// Supply the user-owned retention grace period (hours) for
    /// `sweep_expired_defeated`. Unset means sweeping is paused.
    pub fn with_retirement_grace_hours(mut self, hours: f64) -> Self {
        self.retirement_grace_hours = Some(hours);
        self
    }

    pub async fn connect(cfg: &Config) -> Result<Self> {
        db::migrate(&cfg.database).await?;
        let client = db::connect(&cfg.database).await?;
        let embeddings = cfg.embeddings.as_ref().map(make_backend);
        let mut store = AgeStore::new(client, cfg.database.dbname.clone())?;
        if let Some(cfg) = &cfg.embeddings {
            store.configure_encoder(cfg);
        }
        Ok(Self {
            store,
            inference: InferenceEngine::new(),
            embeddings,
            retirement_grace_hours: cfg.retirement.as_ref().map(|r| r.grace_hours),
        })
    }

    /// Restore the database transport between requests while preserving the service configuration.
    pub async fn reconnect_database_if_closed(&self, cfg: &Config) -> Result<()> {
        self.store.reconnect_if_closed(&cfg.database).await
    }

    /// A shutdown error can arrive before the driver's client reports closure.
    pub async fn database_connection_lost(&self, error: &anyhow::Error) -> bool {
        use tokio_postgres::error::SqlState;

        let disconnected = error.chain().any(|cause| {
            cause
                .downcast_ref::<tokio_postgres::Error>()
                .is_some_and(|cause| {
                    cause.is_closed()
                        || cause.code().is_some_and(|state| {
                            state.code().starts_with("08")
                                || state == &SqlState::ADMIN_SHUTDOWN
                                || state == &SqlState::CRASH_SHUTDOWN
                        })
                })
        });
        disconnected || self.store.connection_is_closed().await
    }

    /// Publish a belief with an explicitly selected indexed supporting passage.
    pub async fn add_belief(
        &self,
        content: &str,
        probability: f64,
        confidence: f64,
        memory_type: MemoryType,
        supporting_passage_id: Uuid,
    ) -> Result<Belief> {
        let belief = Belief::new(content.to_string(), probability, confidence)?
            .with_memory_type(memory_type);
        self.publish_supported_belief(belief, None, supporting_passage_id)
            .await
    }

    /// Publish a project belief with an explicitly selected supporting passage.
    pub async fn add_belief_in_project(
        &self,
        content: &str,
        probability: f64,
        confidence: f64,
        project: &str,
        memory_type: MemoryType,
        supporting_passage_id: Uuid,
    ) -> Result<Belief> {
        let belief = Belief::new_in_project(
            content.to_string(),
            probability,
            confidence,
            project.to_string(),
        )?
        .with_memory_type(memory_type);
        self.publish_supported_belief(belief, None, supporting_passage_id)
            .await
    }

    /// Direct library write for a separately established source. The
    /// provenance is stored with the graph node, not inferred from its text.
    pub async fn add_independent_belief(
        &self,
        belief: Belief,
        provenance: &crate::learning::IndependentProvenance,
        supporting_passage_id: Uuid,
    ) -> Result<Belief> {
        self.publish_supported_belief(belief, Some(provenance), supporting_passage_id)
            .await
    }

    /// Prepare an agent-selected indexed source and embedding before any
    /// belief is stored. Publication allocates its identity in PostgreSQL.
    pub async fn publish_supported_belief(
        &self,
        belief: Belief,
        provenance: Option<&crate::learning::IndependentProvenance>,
        supporting_passage_id: Uuid,
    ) -> Result<Belief> {
        if let Some(provenance) = provenance {
            provenance.validate()?;
        }
        let passage = self.store.get_chunk_by_id(supporting_passage_id).await?
            .ok_or_else(|| crate::validation::Refusal::invalid(
                crate::validation::Code::MissingReference,
                vec![crate::validation::Segment::Key("supporting_passage_id".into())],
                "The selected supporting passage is not indexed. Use query_document to find a supporting passage and resubmit its existing id. If no passage supports this belief, ask the user before proceeding. No belief was saved."))?;
        if let (Some(project), Some(source_project)) = (&belief.project, &passage.project) {
            if project != source_project {
                return Err(crate::validation::Refusal::invalid(crate::validation::Code::UnsupportedCombination,
                    vec![crate::validation::Segment::Key("supporting_passage_id".into())],
                    "The supporting passage belongs to a different project. Select an indexed passage visible in this belief's project and resubmit.").into());
            }
        }
        let embedder = self.embeddings.as_ref().ok_or_else(|| anyhow::anyhow!(
            "An embedding is required before this belief can be saved. Explain this to the user and configure an embedding provider before retrying. No belief was saved."))?;
        let vectors = embedder
            .embed(std::slice::from_ref(&belief.content))
            .await.map_err(|error| error.context("Embedding preparation failed; no belief was saved. Explain the problem to the user and correct the provider before resubmitting the original request."))?;
        anyhow::ensure!(vectors.len() == 1, "The embedding provider returned the wrong number of vectors. No belief was saved; correct the provider before retrying.");
        self.store
            .publish_supported_belief(belief, provenance, &vectors[0], supporting_passage_id)
            .await.map_err(|error| error.context("Belief publication was not confirmed. Check the stored outcome before resubmitting."))
    }

    /// Prepare all missing or stale eligible vectors, then publish them atomically.
    /// Explicit backfill requires a configured provider.
    pub async fn reembed_missing(&self) -> Result<usize> {
        self.reembed_batches(1).await
    }

    /// Never opt a remote provider into automatic submission of stored text.
    pub async fn restore_local_vectors(cfg: &Config) -> Result<usize> {
        let mut local = cfg.clone();
        let Some(settings) = local.embeddings.as_mut() else {
            return Ok(0);
        };
        if settings.backend != config::EmbeddingBackend::Local {
            return Ok(0);
        }
        settings.batch_size =
            std::num::NonZeroUsize::new(settings.batch_size.map_or(8, |n| n.get().min(8)));
        Self::connect(&local).await?.reembed_batches(512).await
    }

    /// Background recovery commits independent groups. New arrivals cannot
    /// invalidate work prepared for older, unchanged beliefs.
    pub async fn maintain_local_vectors(cfg: &Config) -> Result<usize> {
        let mut local = cfg.clone();
        let Some(settings) = local
            .embeddings
            .as_mut()
            .filter(|e| e.backend == config::EmbeddingBackend::Local)
        else {
            return Ok(0);
        };
        settings.batch_size =
            std::num::NonZeroUsize::new(settings.batch_size.map_or(8, |n| n.get().min(8)));
        let service = Self::connect(&local).await?;
        service.repair_pass().await
    }

    async fn repair_pass(&self) -> Result<usize> {
        let provider = self
            .embeddings
            .as_ref()
            .ok_or_else(|| anyhow::anyhow!("Missing local encoder"))?;
        let jobs = self.store.repair_queue().await?;
        let repair = async |batch: &[(Uuid, String)]| -> Result<usize> {
            // The publication group is not a scheduling unit. Return the
            // shared slot after each belief so a waiting search can run
            // before the next belief, even in a full recovery pass.
            let mut vectors = Vec::with_capacity(batch.len());
            for (_, text) in batch {
                let [vector]: [Vec<f32>; 1] = provider
                    .embed(std::slice::from_ref(text))
                    .await?
                    .try_into()
                    .map_err(|_| anyhow::anyhow!("Expected one vector per repair"))?;
                vectors.push(vector);
            }
            self.store.publish_repairs(batch, &vectors).await
        };
        let mut restored = 0;
        let mut failure = None;
        for group in jobs.chunks(48) {
            match repair(group).await {
                Ok(n) => restored += n,
                Err(e) if group.len() == 1 => failure = Some(e),
                Err(_) => {
                    for job in group {
                        match repair(std::slice::from_ref(job)).await {
                            Ok(n) => restored += n,
                            Err(e) => failure = Some(e),
                        }
                    }
                }
            }
        }
        if let Some(error) = failure {
            return Err(error.context(format!(
                "Repaired {restored} beliefs, some remain unavailable."
            )));
        }
        Ok(restored)
    }

    async fn reembed_batches(&self, size: usize) -> Result<usize> {
        let provider = self
            .embeddings
            .as_ref()
            .ok_or_else(|| anyhow::anyhow!("Configure embeddings before backfill."))?;
        let mut missing: Vec<_> = self.store.missing_vectors().await?.into_iter().collect();
        // Keep similarly sized inputs together to bound padding costs. Each
        // response is paired with its own original identity and exact text.
        missing.sort_by_key(|(_, text)| text.len());
        if missing.is_empty() {
            return Ok(0);
        }
        let mut prepared = Vec::with_capacity(missing.len());
        for batch in missing.chunks(size) {
            let texts: Vec<_> = batch.iter().map(|(_, text)| text.clone()).collect();
            let reply = provider.embed(&texts).await?;
            anyhow::ensure!(
                reply.len() == batch.len() && reply.iter().all(|v| self.store.accepts_vector(v)),
                "Invalid embedding response. No vectors were published."
            );
            for (((id, _), text), vector) in batch.iter().zip(texts).zip(reply) {
                prepared.push((*id, text, vector));
            }
        }
        self.store.publish_missing_vectors(&prepared).await
    }

    /// Prepare one belief outside a backfill operation.
    ///
    /// A backfill entry is checked against the store right before its vector
    /// is written: a belief (or its whole project) deleted while the embedding
    /// was being computed has revoked the work — the vector must not be
    /// published late for a belief that no longer exists.
    pub async fn embed_and_store_belief(&self, belief: &Belief) -> Result<()> {
        if let Some(embedder) = &self.embeddings {
            let vecs = embedder
                .embed(std::slice::from_ref(&belief.content))
                .await?;
            let [v] = vecs.as_slice() else {
                anyhow::bail!("Expected a single embedding. No vector was saved.");
            };
            self.store.publish_current_vector(belief, v).await?;
        }
        Ok(())
    }

    /// Belief IDs that already have a vector stored in `belief_embeddings`.
    /// Used by the `reembed` CLI to skip beliefs whose vectors are already
    /// populated (idempotent backfill).
    pub async fn list_embedded_belief_ids(&self) -> Result<Vec<Uuid>> {
        self.store.list_embedded_belief_ids().await
    }

    /// Delete a belief and all its edges by ID. Returns true if found.
    pub async fn delete_belief(&self, id: Uuid) -> Result<bool> {
        self.store.delete_belief(id).await
    }

    /// Delete all beliefs and DocumentChunks tagged with the given project.
    /// Returns the combined count of vertices removed.
    pub async fn delete_project(&self, project: &str) -> Result<usize> {
        let (belief_count, chunk_count) = self.store.delete_project_complete(project).await?;
        Ok(belief_count + chunk_count)
    }

    /// Get a pattern by ID.
    pub async fn get_pattern(&self, id: Uuid) -> Result<Option<Pattern>> {
        self.store.get_pattern(id).await
    }

    /// Delete a pattern and all its edges by ID. Returns true if found.
    pub async fn delete_pattern(&self, id: Uuid) -> Result<bool> {
        self.store.delete_pattern(id).await
    }

    /// Add a new pattern.
    pub async fn add_pattern(
        &self,
        situation: &str,
        approach: &str,
        success_rate: f64,
    ) -> Result<Pattern> {
        let pattern = Pattern::new(situation.to_string(), approach.to_string(), success_rate)?;
        self.store.insert_pattern(&pattern).await
    }

    /// Add an edge between two beliefs. Validates both exist.
    /// For CONTRADICTS, inserts bidirectionally.
    /// For DEFEATS, inserts the edge then triggers defeat propagation from from_id.
    pub async fn add_edge(
        &self,
        from_id: Uuid,
        to_id: Uuid,
        edge_type: EdgeType,
        weight: f64,
    ) -> Result<()> {
        let w = Probability::new(weight)?;
        if edge_type == EdgeType::Contradicts {
            self.store.insert_contradicts(from_id, to_id, w).await?;
        } else {
            let edge = graph::Edge::new(from_id, to_id, edge_type, weight)?;
            if edge_type == EdgeType::Defeats {
                self.store.insert_edge_and_propagate(&edge).await?;
            } else {
                self.store.insert_edge(&edge).await?;
            }
        }
        Ok(())
    }

    /// Get a belief by ID.
    pub async fn get_belief(&self, id: Uuid) -> Result<Option<Belief>> {
        self.store.get_belief(id).await
    }

    /// List beliefs. When `project` is given, restricts to beliefs tagged with
    /// that project plus untagged (global) beliefs; `None` lists everything.
    pub async fn list_beliefs(&self, project: Option<&str>) -> Result<Vec<Belief>> {
        self.list_beliefs_filtered(project, None).await
    }

    /// Like `list_beliefs`, with an optional `memory_type` filter. Used by the
    /// consolidation workflow to find orphaned Working beliefs (e.g. left behind
    /// by an interrupted prior session) without pulling the whole scope through
    /// context. NOTE: this filters by type only — it has no session-identity
    /// concept, so on a shared DB with concurrent sessions it cannot distinguish
    /// "my session's" Working beliefs from another session's in-flight ones.
    /// A session should track the IDs of the Working beliefs it itself wrote
    /// (already known from its own insert_belief calls) as the primary
    /// consolidation mechanism; this filter is for orphan cleanup only.
    pub async fn list_beliefs_filtered(
        &self,
        project: Option<&str>,
        memory_type: Option<graph::MemoryType>,
    ) -> Result<Vec<Belief>> {
        let all = match project {
            Some(p) => self.store.list_beliefs_by_project(p).await?,
            None => self.store.list_beliefs().await?,
        };
        Ok(match memory_type {
            Some(mt) => all.into_iter().filter(|b| b.memory_type == mt).collect(),
            None => all,
        })
    }

    pub async fn list_beliefs_page(
        &self,
        project: Option<&str>,
        memory_type: Option<MemoryType>,
        limit: usize,
        offset: usize,
    ) -> Result<serde_json::Value> {
        let (beliefs, total) = self
            .store
            .list_beliefs_page(project, memory_type, limit, offset)
            .await?;
        let end = offset.saturating_add(beliefs.len());
        Ok(
            serde_json::json!({"beliefs":beliefs,"total":total,"offset":offset,"next_offset":(end<total).then_some(end)}),
        )
    }

    /// List patterns. Same project-scoping semantics as `list_beliefs`.
    pub async fn list_patterns(&self, project: Option<&str>) -> Result<Vec<Pattern>> {
        match project {
            Some(p) => self.store.list_patterns_by_project(p).await,
            None => self.store.list_patterns().await,
        }
    }

    /// Run defeat propagation from a seed belief ID.
    /// Loads the downstream subgraph and all edges among it, applies attenuate/boost,
    /// and writes updated probabilities back to the store.
    pub async fn propagate_from(&self, seed_id: Uuid) -> Result<Vec<(Uuid, Probability)>> {
        self.store.propagate_locked(seed_id).await
    }

    /// Counterfactual projection P(· | do(target = value)). Read-only: computes
    /// and returns projected probabilities for the causal descendants of
    /// `target`; does NOT write to the store. Contrast `propagate_from`, which
    /// mutates. The do-operator severs `target`'s incoming edges and propagates
    /// along CAUSES edges only (see `InferenceEngine::intervene`).
    pub async fn query_intervention(
        &self,
        target_id: Uuid,
        value: f64,
    ) -> Result<Vec<(Uuid, Probability)>> {
        let value = Probability::new(value)?;
        if self.store.get_belief(target_id).await?.is_none() {
            anyhow::bail!("belief {} not found", target_id);
        }
        let mut downstream = self.store.get_causal_downstream_beliefs(target_id).await?;
        let (learning_mass, _) = self.store.learning_overlay().await?;
        let grounding_mass = self.store.get_grounding_mass_all().await?;
        for belief in &mut downstream {
            belief.alpha0 += grounding_mass.get(&belief.id).copied().unwrap_or(0.0);
            if let Some((a, b)) = learning_mass.get(&belief.id) {
                belief.alpha0 += a;
                belief.beta0 += b;
            }
        }
        let mut ids: Vec<Uuid> = downstream.iter().map(|b| b.id).collect();
        ids.push(target_id);
        // Complete incoming edges of every descendant, with source means — so a
        // genuine CO-CAUSE outside the descendant set still counts (spec
        // Mimir.Inference keep-causes-into-nontarget). Surgery (in `intervene`)
        // then cuts only edges INTO the target.
        let incoming = self.store.get_incoming_edges(&ids).await?;
        let edges = strip_source_means(&incoming);
        let external_means = external_means_from(&incoming, &ids);
        // No writeback — this is a hypothetical projection.
        self.inference
            .intervene(target_id, value, &downstream, &edges, &external_means)
    }

    /// Get active contradictions in the graph. Project-scoped the same way as
    /// `list_beliefs`: a pair is included only if both endpoints are visible
    /// in scope (tagged with `project` or untagged).
    pub async fn get_contradictions(&self, project: Option<&str>) -> Result<Vec<(Uuid, Uuid)>> {
        let pairs = match project {
            Some(p) => self.store.get_contradiction_pairs_by_project(p).await?,
            None => self.store.get_contradiction_pairs().await?,
        };
        if pairs.is_empty() {
            return Ok(vec![]);
        }

        let beliefs = match project {
            Some(p) => self.store.list_beliefs_by_project(p).await?,
            None => self.store.list_beliefs().await?,
        };
        let belief_map: std::collections::HashMap<Uuid, &Belief> =
            beliefs.iter().map(|b| (b.id, b)).collect();

        Ok(self
            .inference
            .detect_active_contradictions(&belief_map, &pairs))
    }

    /// Apply time decay to beliefs, write updates. `project`, when given,
    /// restricts the sweep to that project's beliefs plus untagged (global)
    /// beliefs (same semantics as `list_beliefs`) — a caller working in one
    /// project should not silently perturb another project's beliefs.
    /// decay_factor defaults to 0.99 (~1% per day) if not provided.
    /// Grounded beliefs resist decay in proportion to their total grounding mass
    /// (spec Mimir.Beta CCoupling.coupling-increases-strength).
    pub async fn decay_beliefs(
        &self,
        decay_factor: Option<f64>,
        project: Option<&str>,
    ) -> Result<usize> {
        self.store
            .decay_locked(decay_factor.unwrap_or(0.99), project)
            .await
    }

    /// Delete defeated beliefs whose grace period has elapsed (attenuated
    /// deletion, not immediate hard deletion at record_defeat time). A
    /// defeated belief is deleted only once its probability has
    /// decayed below `prob_threshold` AND the configured
    /// `[retirement].grace_hours` has passed since it
    /// was last defeated, with no intervening reversal — this gives a wrong
    /// `record_defeat` call time to be caught and reversed before its target
    /// is permanently removed. The grace period is the user's configuration,
    /// never a per-call argument; when it is unset the sweep refuses and
    /// deletes nothing. `project`, when given, restricts the sweep to
    /// that project's beliefs plus untagged (global) ones, same semantics as
    /// `decay_beliefs` — a caller working in one project should not silently
    /// delete another project's beliefs. Returns the number of beliefs deleted.
    pub async fn sweep_expired_defeated(
        &self,
        prob_threshold: f64,
        project: Option<&str>,
    ) -> Result<usize> {
        let grace_hours = self.retirement_grace_hours.ok_or_else(|| {
            anyhow::anyhow!(
                "Sweeping is paused: [retirement].grace_hours is unset. No deletion was attempted. \
                 Ask the user to choose a retention period in configuration, then retry. \
                 Do not choose it for the user or pass a per-call override."
            )
        })?;
        let threshold = Probability::new(prob_threshold)?;
        anyhow::ensure!(
            grace_hours.is_finite() && grace_hours >= 0.0,
            "Retirement grace must be a finite nonnegative number of hours."
        );
        self.store
            .sweep_defeated(project, threshold, grace_hours)
            .await
    }

    /// Hybrid retrieval ranked by weighted Reciprocal Rank Fusion.
    ///
    /// Candidate selection: the union of (a) token/keyword matches (beliefs whose
    /// lowercased content contains a query term, ranked by distinct-term match
    /// count) and (b) vector cosine top-k over `belief_embeddings` (when an
    /// embedding backend is configured; empty otherwise), expanded along
    /// SUPPORTS/CAUSES edges.
    ///
    /// Final order: weighted RRF over THREE ranked lists — semantic (vector),
    /// lexical (token), and the belief-probability PRIOR (candidates by
    /// probability desc). RRF fuses ranks (scale-agnostic); the weights let the
    /// reliable semantic leg lead while probability remains a real ranking signal
    /// rather than a tiebreaker or a naked multiply. Spec: `Mimir.Graph`
    /// (query_relevant section). `limit = 0` means no limit.
    /// `project`, when given, restricts the candidate pool (token, vector,
    /// probability-prior, and graph-expansion legs) to beliefs tagged with
    /// that project plus untagged (global) beliefs — see `list_beliefs`.
    pub async fn query_relevant(
        &self,
        query: &str,
        limit: usize,
        project: Option<&str>,
        prefer_type: Option<MemoryType>,
    ) -> Result<RetrievalReport<Belief>> {
        self.with_retrieval(query, project, async |client, rows| {
            self.rank_snapshot(client, query, limit, project, prefer_type, rows)
                .await
        })
        .await
    }

    // All database-dependent legs, including the caller's final projection,
    // use a single repeatable-read view. Never retain a client guard or a
    // transaction while a provider is running.
    async fn with_retrieval<T>(
        &self,
        query: &str,
        project: Option<&str>,
        finish: impl AsyncFnOnce(&tokio_postgres::Client, SearchRows) -> Result<T>,
    ) -> Result<T> {
        let mut embedding = None;
        loop {
            let mut client = self.store.retrieval_client().await;
            let tx = client
                .build_transaction()
                .read_only(true)
                .isolation_level(tokio_postgres::IsolationLevel::RepeatableRead)
                .start()
                .await?;
            let superseded = AgeStore::superseded_in(&tx).await?;
            if let Some(provider) = &self.embeddings {
                if embedding.is_none()
                    && !query.trim().is_empty()
                    && self
                        .store
                        .has_eligible_on(tx.client(), project, &superseded)
                        .await?
                {
                    tx.commit().await?;
                    drop(client);

                    drop(superseded);
                    embedding = Some(
                        provider
                            .query(&[query.to_owned()])
                            .await
                            .map_err(|e| e.to_string()),
                    );
                    continue;
                }
            }
            let lower = query.to_lowercase();
            let terms: Vec<_> = lower.split_whitespace().collect();
            let vector = match &embedding {
                Some(Ok(vs)) if vs.len() == 1 && self.store.accepts_vector(&vs[0]) => {
                    Some(vs[0].as_slice())
                }
                _ => None,
            };
            let (beliefs, original) = if AgeStore::projection_current(tx.client()).await? {
                (
                    self.store
                        .search_entries(tx.client(), project, &superseded, &terms, vector)
                        .await?,
                    None,
                )
            } else {
                let mut rows = match project {
                    Some(p) => {
                        self.store
                            .list_beliefs_by_project_on(tx.client(), p)
                            .await?
                    }
                    None => self.store.list_beliefs_on(tx.client()).await?,
                };
                rows.retain(|b| {
                    b.memory_type != MemoryType::Working && !superseded.contains(&b.id)
                });
                (
                    rows.iter()
                        .map(|b| SearchEntry {
                            id: b.id,
                            hits: SearchEntry::hits(&b.content, &terms),
                            distance: None,
                            probability: b.probability,
                            memory_type: b.memory_type,
                        })
                        .collect(),
                    Some(rows),
                )
            };
            let rows = SearchRows {
                beliefs,
                original,
                superseded,
                embedding,
            };
            let answer = finish(tx.client(), rows).await?;
            tx.commit().await?;
            return Ok(answer);
        }
    }

    async fn rank_snapshot(
        &self,
        client: &tokio_postgres::Client,
        query: &str,
        limit: usize,
        project: Option<&str>,
        prefer_type: Option<MemoryType>,
        rows: SearchRows,
    ) -> Result<RetrievalReport<Belief>> {
        let SearchRows {
            beliefs: all,
            original,
            superseded,
            embedding,
        } = rows;
        if all.is_empty() {
            return Ok(RetrievalReport {
                context: query.to_string(),
                beliefs: Vec::new(),
                semantic_search: SemanticSearchStatus::no_eligible_beliefs(),
            });
        }

        // ── Token list: beliefs whose lowercased content contains at least one
        //    query term, ranked by term match count desc (tiebreak:
        //    probability desc).
        let unsupported = query.trim().is_empty();
        let mut scored: Vec<_> = all.iter().filter(|b| b.hits > 0).collect();
        scored.sort_by(|a, b| {
            b.hits.cmp(&a.hits).then_with(|| {
                b.probability
                    .value()
                    .partial_cmp(&a.probability.value())
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
        });
        let token_ranked: Vec<_> = scored.into_iter().map(|b| b.id).collect();
        // Rank all eligible embeddings before the response limit is applied.
        // An unusable provider response leaves lexical and graph retrieval available.
        let (vector_ranked, semantic_search): (Vec<Uuid>, SemanticSearchStatus) = match embedding {
            _ if unsupported => (Vec::new(), SemanticSearchStatus::unsupported_query()),
            None => (Vec::new(), SemanticSearchStatus::not_configured()),
            Some(reply) => match reply {
                Ok(vectors) => match vectors.as_slice() {
                    [vector] if self.store.accepts_vector(vector) => {
                        let ids: std::collections::HashSet<_> = all.iter().map(|b| b.id).collect();
                        anyhow::ensure!(
                            ids.len() == all.len(),
                            "Duplicate belief identity in search scope"
                        );
                        let ranked = if let Some(full) = original.as_ref() {
                            self.store
                                .rank_eligible_belief_vectors_on(client, vector, full)
                                .await?
                        } else {
                            SearchEntry::ranked(&all)
                        };
                        let status = SemanticSearchStatus::coverage(ranked.len(), ids.len());
                        (ranked, status)
                    }
                    _ => (Vec::new(), SemanticSearchStatus::invalid_provider_reply()),
                },
                Err(e) => {
                    tracing::warn!(
                        error = %e,
                        "embedder failed for query — using lexical and graph retrieval. \
                         Verify [embeddings] config and that the model is reachable."
                    );
                    (Vec::new(), SemanticSearchStatus::provider_failure(&e))
                }
            },
        };

        // ── Candidate seed set: the deduplicated union of the token and vector
        //    lists (final order is decided later by weighted RRF, so only
        //    membership matters here). token_ranked / vector_ranked stay owned for
        //    that fusion.
        let mut seen = std::collections::HashSet::new();
        let seed_ids: Vec<Uuid> = token_ranked
            .iter()
            .chain(vector_ranked.iter())
            .copied()
            .filter(|id| seen.insert(*id))
            .collect();
        if seed_ids.is_empty() {
            return Ok(RetrievalReport {
                context: query.to_string(),
                beliefs: Vec::new(),
                semantic_search,
            });
        }

        // ── Materialise the candidate beliefs from the already-loaded list.
        let by_id: std::collections::HashMap<Uuid, &SearchEntry> =
            all.iter().map(|b| (b.id, b)).collect();
        let mut matched: Vec<&SearchEntry> = seed_ids
            .iter()
            .filter_map(|id| by_id.get(id).copied())
            .collect();

        if let Some(p) = project.filter(|_| matched.len() < by_id.len()) {
            let matched_ids: Vec<Uuid> = matched.iter().map(|b| b.id).collect();
            let mut prefetched = self
                .store
                .get_direct_downstream_batch_by_project_on(client, &matched_ids, p)
                .await?;
            for id in matched_ids {
                // Hop-by-hop BFS through in-scope nodes only, so a node
                // reached solely via an out-of-scope intermediate is
                // correctly excluded — AGE can't express per-hop-node
                // filtering inside one variable-length-path query (see
                // get_direct_downstream_by_project's doc comment), so the
                // unbounded closure `get_downstream_beliefs` + an
                // endpoint-only filter would admit that bridging case.
                let mut frontier = vec![id];
                while !frontier.is_empty() {
                    let mut next_frontier = Vec::new();
                    for fid in frontier {
                        let neighbors = match prefetched.remove(&fid) {
                            Some(rows) => rows,
                            None => {
                                self.store
                                    .get_direct_downstream_by_project_on(client, fid, p)
                                    .await?
                            }
                        };
                        for b in neighbors {
                            if b.memory_type == MemoryType::Working || superseded.contains(&b.id) {
                                continue;
                            }
                            // RetrievalProtocol.appendNew keeps one identity set
                            // across all seeds. Only fresh eligible rows add work.
                            if seen.insert(b.id) {
                                next_frontier.push(b.id);
                                matched.push(
                                    by_id
                                        .get(&b.id)
                                        .copied()
                                        .context("downstream outside search scope")?,
                                );
                            }
                        }
                    }
                    frontier = next_frontier;
                }
            }
        } else if matched.len() < by_id.len() {
            // The eligible pool already excludes working and superseded rows.
            // They can still connect visible endpoints in an unscoped search.
            let links = self.store.retrieval_links_on(client).await?;
            let extra = unscoped_descendants(&seed_ids, links);
            matched.extend(extra.iter().filter_map(|id| by_id.get(id).copied()));
        }

        // ── Final ranking: weighted Reciprocal Rank Fusion of THREE ranked lists
        //    — semantic (vector), lexical (token), and the belief-probability
        //    PRIOR. RRF is score-agnostic: it fuses RANKS, sidestepping the
        //    mutually-incompatible cosine / token-count / probability scales
        //    (Cormack 2009; the standard hybrid-search fusion). Per-list weights
        //    let the reliable semantic leg lead while the probability prior stays a
        //    GENUINE ranking signal — a full ranked list, not a tiebreaker and not
        //    the old unprincipled `rrf_score × probability` (which multiplied a
        //    rank-reciprocal by a probability and so let a slightly-higher-p but
        //    irrelevant belief bury a strong semantic match). Folding a static
        //    quality/prior signal in as a weighted retriever is the documented
        //    Elastic weighted-RRF approach.
        // Weights reflect each signal's reliability: the semantic (vector) leg is
        // the trustworthy relevance signal and leads; the substring token leg is
        // noisy (it matches common words) so it only supplements; the probability
        // prior is a gentle nudge — enough to reorder similarly-relevant beliefs,
        // never enough to lift an irrelevant-but-confident belief over a strong
        // semantic match (the exact failure of the old `rrf × probability`).
        const W_VECTOR: f64 = 1.0;
        const W_TOKEN: f64 = 0.3;
        const W_PRIOR: f64 = 0.1;
        // Type-preference leg: only present when the caller passes prefer_type.
        // Deliberately higher than W_TOKEN+W_PRIOR combined (0.4), not just
        // W_PRIOR alone: token and prior are both derived from the same
        // underlying candidate order, so near-duplicate/tied beliefs (the
        // common case this feature targets — see the DEFEATS/redundancy work
        // in section 1/2 of the same doc) inherit a correlated tie-break bias
        // from BOTH legs at once. A weight matching only W_PRIOR (0.1) is
        // invisible against that combined ~0.0001 bias — verified by a failing
        // test at 0.1 before this was raised. 0.5 clears the combined bias
        // with margin while staying far below W_VECTOR (1.0), so a real
        // semantic match still always wins over type preference alone.
        const W_TYPE: f64 = 0.5;
        // Prior list: the candidate set ranked by probability descending.
        let mut prior = matched.clone();
        prior.sort_by(|a, b| {
            b.probability
                .value()
                .partial_cmp(&a.probability.value())
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        let prior_ranked: Vec<_> = prior.into_iter().map(|b| b.id).collect();
        // Type-preference list: matching-type beliefs first (stable order
        // preserved within each half), so they occupy the low-rank/high-weight
        // slots of this list without affecting the other two legs at all.
        let type_ranked: Vec<Uuid> = match prefer_type {
            Some(pt) => {
                let (mut preferred, mut rest): (Vec<Uuid>, Vec<Uuid>) = (Vec::new(), Vec::new());
                for b in &matched {
                    if b.memory_type == pt {
                        preferred.push(b.id);
                    } else {
                        rest.push(b.id);
                    }
                }
                preferred.append(&mut rest);
                preferred
            }
            None => Vec::new(),
        };
        let fused = weighted_rrf(&[
            (vector_ranked.as_slice(), W_VECTOR),
            (token_ranked.as_slice(), W_TOKEN),
            (prior_ranked.as_slice(), W_PRIOR),
            (type_ranked.as_slice(), W_TYPE),
        ]);
        rank_and_limit(&mut matched, &fused, limit);
        let ordered: Vec<_> = matched.iter().map(|b| b.id).collect();
        let matched = if let Some(rows) = original {
            let mut full: std::collections::HashMap<_, _> =
                rows.into_iter().map(|b| (b.id, b)).collect();
            ordered
                .iter()
                .map(|id| full.remove(id).context("missing ranked belief"))
                .collect::<Result<Vec<_>>>()?
        } else {
            AgeStore::hydrate(client, &ordered).await?
        };
        Ok(RetrievalReport {
            context: query.to_string(),
            beliefs: matched,
            semantic_search,
        })
    }

    // -----------------------------------------------------------------------
    // Document RAG
    // -----------------------------------------------------------------------

    /// Parse a markdown file into chunks, embed each one, and store in AGE +
    /// chunk_embeddings.  Replaces any existing chunks for the same path.
    /// Returns the number of chunks loaded.
    ///
    /// `path` is canonicalized before use as the document identity key (both
    /// for the replace-on-reload lookup and for the stored `documentPath`).
    /// Document identity in the store is an exact string match on
    /// `documentPath` (`AgeStore::get_chunk_ids_for_document`) with no
    /// normalization of its own — without canonicalizing here, loading the
    /// same file via a relative path and later via an absolute path (or any
    /// two distinct spellings of the same file) creates two independent
    /// chunk sets instead of replacing one, since neither string matches the
    /// other. Canonicalizing collapses that to one identity per real file.
    pub async fn load_document(&self, path: &str, project: Option<&str>) -> Result<usize> {
        let embedder = self.embeddings.as_ref().ok_or_else(|| {
            anyhow::anyhow!("embeddings not configured — add [embeddings] to config.toml")
        })?;

        let canonical = std::fs::canonicalize(path)
            .map_err(|e| anyhow::anyhow!("cannot resolve {}: {}", path, e))?;
        let path = canonical.to_string_lossy().into_owned();
        let path = path.as_str();

        let text = std::fs::read_to_string(path)
            .map_err(|e| anyhow::anyhow!("cannot read {}: {}", path, e))?;

        let chunks = parse_markdown(&text, path, project);
        let count = chunks.len();

        // Embed all chunks in one batch call where possible.
        let texts: Vec<String> = chunks.iter().map(|c| c.content.clone()).collect();
        let embeddings = embedder.embed(&texts).await?;

        // DocumentLoading: preparation precedes one paired publication.
        self.store
            .replace_document(path, &chunks, &embeddings)
            .await?;

        Ok(count)
    }

    /// Remove all chunks (and their embeddings) for the given document path.
    /// Returns the number of chunks cleared. Returns 0 if never loaded.
    ///
    /// Attempts the same canonicalization `load_document` applies, so
    /// `clear_document` can be called with any path spelling that resolves
    /// to the same file `load_document` stored it under. Falls back to the
    /// raw path string if canonicalization fails (e.g. the file was deleted
    /// after loading) — that only matches a chunk set stored under that
    /// exact raw path, same limitation clear_document always had.
    pub async fn clear_document(&self, path: &str) -> Result<usize> {
        let canonical_owned;
        let path: &str = match std::fs::canonicalize(path) {
            Ok(p) => {
                canonical_owned = p.to_string_lossy().into_owned();
                canonical_owned.as_str()
            }
            Err(_) => path,
        };
        self.store.clear_document(path).await
    }

    /// Search one read-only view of demonstrably indexed document passages.
    pub async fn query_document(
        &self,
        context: &str,
        project: Option<&str>,
        limit: Option<usize>,
    ) -> Result<Vec<QueryResult>> {
        use crate::validation::{Code, Refusal, Segment};
        if context.trim().is_empty() {
            return Err(Refusal::invalid(
                Code::EmptyText,
                vec![Segment::Key("context".into())],
                "Document search requires nonblank context. Supply the text or question to search for, then resubmit.",
            ).into());
        }
        anyhow::ensure!(
            limit != Some(0),
            "Document search limit must be positive when supplied."
        );
        let embedder = self.embeddings.as_ref().ok_or_else(|| anyhow::anyhow!(
            "Semantic document search is unavailable because no embedding provider is configured. Configure an embedding provider and retry."
        ))?;
        let vectors = embedder
            .query(&[context.to_string()])
            .await
            .map_err(|error| error.context(
                "Semantic document search is unavailable because the embedding provider failed. Resolve the provider failure and retry."
            ))?;
        let query_vector = match vectors.as_slice() {
            [vector] if usable_cosine_vector(vector) => vector,
            _ => anyhow::bail!("Semantic document search is unavailable. The embedding provider must return one finite, nonzero vector for the query. Correct the provider and retry."),
        };
        self.store
            .query_document_hits(query_vector, project, limit)
            .await
            .map_err(|error| error.context(
                "Semantic document search is unavailable because the index could not be searched. Resolve the reported database or index problem and retry."
            ))
    }

    // -----------------------------------------------------------------------
    // Evidence edges (Phase 4 C-core): documents grounding beliefs
    // -----------------------------------------------------------------------

    /// Attach a document chunk to a belief as grounding evidence (GROUNDS edge).
    /// Positive weight recalculates the belief and its inference dependents.
    /// Zero weight records the passage without changing their values.
    pub async fn add_evidence(&self, belief_id: Uuid, chunk_id: Uuid, weight: f64) -> Result<()> {
        self.store
            .insert_evidence(chunk_id, belief_id, Probability::new(weight)?)
            .await
    }

    /// Remove all grounding links between this belief and passage.
    pub async fn delete_evidence(&self, belief_id: Uuid, chunk_id: Uuid) -> Result<()> {
        self.store.delete_evidence(chunk_id, belief_id).await
    }

    /// The grounding passages for a single belief, strongest first.
    pub async fn evidence_for_belief(
        &self,
        belief_id: Uuid,
        limit: Option<usize>,
    ) -> Result<Vec<EvidenceRef>> {
        let mut evidence = self.store.read_evidence(&[belief_id], limit).await?;
        Ok(evidence.remove(&belief_id).unwrap_or_default())
    }

    /// Run the ordinary search and attach grounding passages in belief order.
    pub async fn query_relevant_grounded(
        &self,
        query: &str,
        limit: usize,
        evidence_per_belief: Option<usize>,
        project: Option<&str>,
        prefer_type: Option<MemoryType>,
    ) -> Result<RetrievalReport<GroundedBelief>> {
        self.with_retrieval(query, project, async |client, rows| {
            let report = self
                .rank_snapshot(client, query, limit, project, prefer_type, rows)
                .await?;
            let ids: Vec<_> = report.beliefs.iter().map(|belief| belief.id).collect();
            let mut evidence = self
                .store
                .read_evidence_on(client, &ids, evidence_per_belief)
                .await?;
            let beliefs = report
                .beliefs
                .into_iter()
                .map(|belief| GroundedBelief {
                    evidence: evidence.remove(&belief.id).unwrap_or_default(),
                    belief,
                })
                .collect();
            Ok(RetrievalReport {
                context: report.context,
                beliefs,
                semantic_search: report.semantic_search,
            })
        })
        .await
    }

    /// Collect graph statistics.
    /// Current, usable receipts and eligible beliefs in one snapshot.
    pub async fn embedding_coverage(&self) -> Result<Option<(usize, usize)>> {
        if self.embeddings.is_none() {
            return Ok(None);
        }
        let (count, missing) = self.store.inventory().await?;
        Ok(Some((count - missing.len(), count)))
    }

    pub async fn stats(&self) -> Result<MimirStats> {
        self.store.stats().await
    }
}

pub mod operations;

trait Ranked {
    fn identity(&self) -> Uuid;
}
impl Ranked for Belief {
    fn identity(&self) -> Uuid {
        self.id
    }
}
impl Ranked for &SearchEntry {
    fn identity(&self) -> Uuid {
        self.id
    }
}
fn rank_and_limit(
    matched: &mut Vec<impl Ranked>,
    fused: &std::collections::HashMap<Uuid, f64>,
    limit: usize,
) {
    // Read each fused score once. Stable ties preserve the candidate order.
    let mut scored: Vec<_> = matched
        .drain(..)
        .map(|item| (fused.get(&item.identity()).copied().unwrap_or(0.0), item))
        .collect();
    scored.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap_or(std::cmp::Ordering::Equal));
    if limit > 0 {
        scored.truncate(limit);
    }
    matched.extend(scored.into_iter().map(|(_, item)| item));
}

#[cfg(test)]
mod fusion_tests {
    use super::*;

    fn belief(text: &str) -> Belief {
        Belief::new(text.into(), 0.5, 0.5).unwrap()
    }

    #[test]
    fn close_scores_are_distinct_before_the_cutoff() {
        let a = belief("A");
        let b = belief("B");
        let ranked = |i: usize, j: usize| {
            let mut ids: Vec<_> = (0..=i.max(j)).map(|_| Uuid::new_v4()).collect();
            ids[i] = a.id;
            ids[j] = b.id;
            ids
        };
        // RetrievalRanking's worked example. Binary32 accumulation ties these two.
        let scores = weighted_rrf(&[
            (&ranked(3, 4), 1.0),
            (&ranked(27, 16), 0.3),
            (&ranked(8, 22), 0.1),
        ]);
        assert_eq!(scores[&a.id], 1.0_f64 / 63.0 + 0.3 / 87.0 + 0.1 / 68.0);
        assert_eq!(scores[&b.id], 1.0_f64 / 64.0 + 0.3 / 76.0 + 0.1 / 82.0);
        let winner = b.id;
        let mut matched = vec![a, b];
        rank_and_limit(&mut matched, &scores, 1);
        assert_eq!(matched.len(), 1);
        assert_eq!(matched[0].id, winner);
    }

    #[test]
    fn exact_ties_keep_input_order_with_and_without_a_limit() {
        let a = belief("A");
        let b = belief("B");
        let expected = [b.id, a.id];
        let scores = [(a.id, 0.125), (b.id, 0.125)].into_iter().collect();
        let mut matched = vec![b, a];
        rank_and_limit(&mut matched, &scores, 0);
        assert_eq!([matched[0].id, matched[1].id], expected);
        rank_and_limit(&mut matched, &scores, 1);
        assert_eq!(matched.len(), 1);
        assert_eq!(matched[0].id, expected[0]);
    }
}

#[cfg(test)]
mod coverage_tests {
    use super::*;

    #[test]
    fn only_full_coverage_is_performed() {
        for total in 1..=32 {
            assert!(matches!(
                SemanticSearchStatus::coverage(0, total),
                SemanticSearchStatus::NotAvailable {
                    cause: SemanticUnavailableCause::MissingIndex,
                    ..
                }
            ));
            for scored in 1..total {
                assert_eq!(
                    SemanticSearchStatus::coverage(scored, total),
                    SemanticSearchStatus::Degraded
                );
            }
            assert_eq!(
                SemanticSearchStatus::coverage(total, total),
                SemanticSearchStatus::Performed
            );
        }
    }
}
