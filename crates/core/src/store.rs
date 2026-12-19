mod conformance;
mod learning;
use anyhow::{bail, ensure, Context, Result};
use chrono::DateTime;
use pgvector::Vector;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use tokio::sync::Mutex;
use tokio_postgres::{Client, Row};
use uuid::Uuid;

use crate::documents::{DocumentChunk, QueryResult};
use crate::graph::{Belief, Edge, EdgeType, MemoryType, Pattern, Probability};

fn retention_duration(hours: f64) -> Result<chrono::Duration> {
    ensure!(
        hours.is_finite() && hours >= 0.0,
        "Invalid retention period."
    );
    if hours == 0.0 {
        return Ok(chrono::Duration::zero());
    }
    // Scale the exact binary significand. A float multiplication can round
    // down to an integer before ceil sees the fractional part.
    let bits = hours.to_bits();
    let exponent = (bits >> 52) as u32;
    let significand = (bits & ((1 << 52) - 1)) | (u64::from(exponent != 0) << 52);
    let numerator = u128::from(significand) * 3_600_000;
    let shift = 1075_u32.saturating_sub(exponent.max(1));
    let millis = if shift >= 128 {
        1
    } else {
        numerator.div_ceil(1_u128 << shift)
    };
    ensure!(
        millis <= i64::MAX as u128,
        "Retention period exceeds the supported range."
    );
    Ok(chrono::Duration::milliseconds(millis as i64))
}

// The approved READ COMMITTED contract requires the application to select
// isolation explicitly. Inheriting REPEATABLE READ could freeze a snapshot
// before the learning advisory lock becomes available.
async fn learning_transaction(client: &mut Client) -> Result<tokio_postgres::Transaction<'_>> {
    Ok(client
        .build_transaction()
        .isolation_level(tokio_postgres::IsolationLevel::ReadCommitted)
        .start()
        .await?)
}

// All learning writers must acquire the same transaction-scoped lock
// before their first application read. Read-only overlays do not contend.
async fn locked_learning_transaction(
    client: &mut Client,
) -> Result<tokio_postgres::Transaction<'_>> {
    let tx = learning_transaction(client).await?;
    tx.query("SELECT pg_advisory_xact_lock(671942183)", &[])
        .await?;
    Ok(tx)
}

// ---------------------------------------------------------------------------
// AGE PREPARE/EXECUTE helpers
//
// AGE requires the agtype parameter to be a real SQL PREPARE parameter ($1),
// not a plain literal interpolated into the Cypher string. The only way to
// achieve this from tokio-postgres is via simple_query (plain text protocol):
//   PREPARE stmt(agtype) AS SELECT … FROM cypher(…, $1) AS (…);
//   EXECUTE stmt('<json>');
//   DEALLOCATE stmt;
//
// Escaping layers for the agtype JSON value in EXECUTE stmt('...'):
//   1. JSON layer: standard JSON string escaping (\, ", and control chars)
//   2. SQL layer:  ' → '' (SQL string literal escaping)
// Single quotes in the content are fine unescaped in JSON; only SQL-level
// doubling is needed for them.
// ---------------------------------------------------------------------------

/// Escape a string for use as a JSON string value inside an agtype literal.
/// Step 1 of the two-layer escaping: JSON layer only. Escapes `\`, `"`, and
/// every JSON-mandated control character (U+0000..U+001F) — an unescaped
/// literal newline/tab/etc in the input would otherwise produce invalid JSON
/// once embedded in the agtype literal, turning a merely-unmatched query into
/// a hard PREPARE/EXECUTE error.
fn json_esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\u{08}' => out.push_str("\\b"),
            '\u{0C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out
}

/// Escape an agtype JSON literal for embedding inside a SQL string literal
/// (the argument to EXECUTE stmt('...')).
/// Step 2: SQL-level single-quote doubling of the full agtype string.
fn sql_esc(agtype_json: &str) -> String {
    agtype_json.replace('\'', "''")
}

/// Run PREPARE / EXECUTE / DEALLOCATE for a Cypher write that takes one
/// agtype parameter, using simple_query (plain-text protocol) so AGE accepts $1.
/// `stmt_name` must be unique per connection; callers use a UUID-derived name.
/// `prepare_sql` is the PREPARE statement (without trailing semicolon).
/// `agtype_json` is the raw JSON object (unescaped); this function applies
/// the SQL-layer escaping before sending.
async fn age_execute(
    client: &Client,
    stmt_name: &str,
    prepare_sql: &str,
    agtype_json: &str,
) -> Result<()> {
    // If PREPARE fails we return early — no session state was created, so
    // DEALLOCATE would error on a non-existent statement. Do NOT move
    // DEALLOCATE above this line.
    client.simple_query(prepare_sql).await?;
    let exec = format!("EXECUTE {}('{}')", stmt_name, sql_esc(agtype_json));
    let result = client.simple_query(&exec).await;
    // DEALLOCATE runs unconditionally after EXECUTE, even on EXECUTE failure,
    // so the session is always left clean.
    let _ = client
        .simple_query(&format!("DEALLOCATE {}", stmt_name))
        .await;
    result?;
    Ok(())
}

/// Like `age_execute`, but for a Cypher read: runs PREPARE / EXECUTE /
/// DEALLOCATE and returns the `SimpleQueryRow`s from EXECUTE (non-Row
/// messages, e.g. the command-complete tag, are dropped). Shared by every
/// `*_by_project`-style scoped read (list_beliefs_by_project,
/// list_patterns_by_project, get_contradiction_pairs_by_project,
/// get_direct_downstream_by_project) so the PREPARE/EXECUTE/DEALLOCATE
/// sequence exists in one place instead of being hand-rolled per method.
async fn age_query_rows(
    client: &Client,
    stmt_name: &str,
    prepare_sql: &str,
    agtype_json: &str,
) -> Result<Vec<tokio_postgres::SimpleQueryRow>> {
    client.simple_query(prepare_sql).await?;
    let exec = format!("EXECUTE {}('{}')", stmt_name, sql_esc(agtype_json));
    let result = client.simple_query(&exec).await;
    let _ = client
        .simple_query(&format!("DEALLOCATE {}", stmt_name))
        .await;
    let msgs = result?;
    Ok(msgs
        .into_iter()
        .filter_map(|m| match m {
            tokio_postgres::SimpleQueryMessage::Row(row) => Some(row),
            _ => None,
        })
        .collect())
}

/// Closed enum for vertex labels used in `count_vertices`. Using an enum
/// instead of `&str` makes it impossible to pass arbitrary user input as a
/// Cypher label.
enum VertexLabel {
    Belief,
    Pattern,
}

impl VertexLabel {
    fn label(self) -> &'static str {
        match self {
            Self::Belief => "Belief",
            Self::Pattern => "Pattern",
        }
    }
}

/// Closed enum for edge labels used in `count_edges_by_label`.
enum EdgeLabel {
    Supports,
    Defeats,
    Causes,
    Contradicts,
}

impl EdgeLabel {
    fn label(self) -> &'static str {
        match self {
            Self::Supports => "SUPPORTS",
            Self::Defeats => "DEFEATS",
            Self::Causes => "CAUSES",
            Self::Contradicts => "CONTRADICTS",
        }
    }
}

/// Guard: Beta counts (and the scalars derived from them) are interpolated into
/// Cypher as bare numeric literals, so a non-finite f64 would render as `inf`/
/// `NaN` — invalid Cypher that fails the query opaquely. The spec models α,β as
/// rationals (always finite); enforce that here before any write.
fn ensure_finite(label: &str, values: &[(&str, f64)]) -> Result<()> {
    for &(field, v) in values {
        if !v.is_finite() {
            bail!("{label}: {field} must be finite, got {v}");
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// AGE column-based row decoding
//
// Instead of returning whole vertex/edge agtype objects (which can't be cast
// to TEXT), we return individual scalar properties. Scalar agtype values
// (strings, numbers) *can* be cast to TEXT via `::text` in the AS-clause.
// ---------------------------------------------------------------------------

/// A row that exposes its columns as text by name, implemented for both the
/// extended-protocol `Row` and the simple-query-protocol `SimpleQueryRow` so
/// `belief_from_row`-style decoding works over either query path.
trait TextRow {
    fn text(&self, name: &str) -> Option<&str>;
}

impl TextRow for Row {
    fn text(&self, name: &str) -> Option<&str> {
        self.get(name)
    }
}

impl TextRow for tokio_postgres::SimpleQueryRow {
    fn text(&self, name: &str) -> Option<&str> {
        self.get(name)
    }
}

/// Decode a `Belief` from a tokio-postgres Row with columns:
///   id TEXT, content TEXT, probability TEXT, confidence TEXT,
///   alpha TEXT, beta TEXT, alpha0 TEXT, beta0 TEXT,
///   created_at TEXT, last_activated_at TEXT, project TEXT
fn belief_from_row(row: &Row) -> Result<Belief> {
    belief_from_text_row(row)
}

/// Same decoding as `belief_from_row`, for rows produced via `simple_query`
/// (used by the PREPARE/EXECUTE-with-agtype-param pattern).
fn belief_from_simple_row(row: &tokio_postgres::SimpleQueryRow) -> Result<Belief> {
    belief_from_text_row(row)
}

fn belief_from_text_row<R: TextRow>(row: &R) -> Result<Belief> {
    let id_str: &str = row
        .text("id")
        .ok_or_else(|| anyhow::anyhow!("missing column id"))?;
    let content: &str = row
        .text("content")
        .ok_or_else(|| anyhow::anyhow!("missing column content"))?;
    let probability_str: &str = row
        .text("probability")
        .ok_or_else(|| anyhow::anyhow!("missing column probability"))?;
    let confidence_str: &str = row
        .text("confidence")
        .ok_or_else(|| anyhow::anyhow!("missing column confidence"))?;
    let created_at_str: &str = row
        .text("created_at")
        .ok_or_else(|| anyhow::anyhow!("missing column created_at"))?;
    let last_activated_str: &str = row
        .text("last_activated_at")
        .ok_or_else(|| anyhow::anyhow!("missing column last_activated_at"))?;
    let project: Option<&str> = row.text("project");

    let id = Uuid::parse_str(id_str)?;
    let probability: f64 = probability_str.parse()?;
    let confidence: f64 = confidence_str.parse()?;
    let created_at = DateTime::parse_from_rfc3339(created_at_str)?.with_timezone(&chrono::Utc);
    let last_activated_at =
        DateTime::parse_from_rfc3339(last_activated_str)?.with_timezone(&chrono::Utc);

    // Beta state: read α/β/α₀/β₀ if present (post-migration 005), else derive
    // them from the stored (probability, confidence) via the prior mapping.
    let alpha_str: Option<&str> = row.text("alpha");
    let beta_str: Option<&str> = row.text("beta");
    let alpha0_str: Option<&str> = row.text("alpha0");
    let beta0_str: Option<&str> = row.text("beta0");

    let alpha: Option<f64> = alpha_str.and_then(|s| s.parse().ok());
    let beta: Option<f64> = beta_str.and_then(|s| s.parse().ok());
    let alpha0: Option<f64> = alpha0_str.and_then(|s| s.parse().ok());
    let beta0: Option<f64> = beta0_str.and_then(|s| s.parse().ok());

    let (derived_a0, derived_b0) = crate::graph::prior_from(probability, confidence);
    let alpha0 = alpha0.unwrap_or(derived_a0);
    let beta0 = beta0.unwrap_or(derived_b0);
    let alpha = alpha.unwrap_or(alpha0);
    let beta = beta.unwrap_or(beta0);

    // Absent or unparseable memory_type (pre-migration rows) decodes as Fact,
    // preserving today's decay behavior for every belief written before this
    // field existed.
    let memory_type: MemoryType = row
        .text("memory_type")
        .and_then(|s| s.parse().ok())
        .unwrap_or_default();

    Belief::from_stored(
        id,
        content.to_owned(),
        alpha,
        beta,
        alpha0,
        beta0,
        created_at,
        last_activated_at,
        memory_type,
        project.map(str::to_owned),
    )
}

/// Decode a `Pattern` from a tokio-postgres Row with columns:
///   id TEXT, situation TEXT, approach TEXT, activation_count TEXT,
///   success_rate TEXT, created_at TEXT
fn pattern_from_row(row: &Row) -> Result<Pattern> {
    pattern_from_text_row(row)
}

/// Same decoding as `pattern_from_row`, for rows produced via `simple_query`.
fn pattern_from_simple_row(row: &tokio_postgres::SimpleQueryRow) -> Result<Pattern> {
    pattern_from_text_row(row)
}

fn pattern_from_text_row<R: TextRow>(row: &R) -> Result<Pattern> {
    let id_str: &str = row
        .text("id")
        .ok_or_else(|| anyhow::anyhow!("missing column id"))?;
    let situation: &str = row
        .text("situation")
        .ok_or_else(|| anyhow::anyhow!("missing column situation"))?;
    let approach: &str = row
        .text("approach")
        .ok_or_else(|| anyhow::anyhow!("missing column approach"))?;
    let activation_count_str: &str = row
        .text("activation_count")
        .ok_or_else(|| anyhow::anyhow!("missing column activation_count"))?;
    let success_rate_str: &str = row
        .text("success_rate")
        .ok_or_else(|| anyhow::anyhow!("missing column success_rate"))?;
    let created_at_str: &str = row
        .text("created_at")
        .ok_or_else(|| anyhow::anyhow!("missing column created_at"))?;
    let project: Option<&str> = row.text("project");

    let id = Uuid::parse_str(id_str)?;
    let activation_count: u32 = activation_count_str.parse()?;
    let success_rate: f64 = success_rate_str.parse()?;
    let created_at = DateTime::parse_from_rfc3339(created_at_str)?.with_timezone(&chrono::Utc);

    Ok(Pattern {
        id,
        situation: situation.to_owned(),
        approach: approach.to_owned(),
        activation_count,
        success_rate: Probability::new(success_rate)?,
        created_at,
        project: project.map(str::to_owned),
    })
}

/// Decode a `DocumentChunk` from a tokio-postgres Row with columns:
///   id TEXT, document_path TEXT, section_path TEXT (agtype list as JSON),
///   content TEXT, parent_id TEXT, project TEXT
fn chunk_from_row(row: &Row) -> Result<DocumentChunk> {
    let id_str: &str = row.get("id");
    let document_path: &str = row.get("document_path");
    let section_path_str: &str = row.get("section_path");
    let content: &str = row.get("content");
    let parent_id_str: Option<&str> = row.get("parent_id");
    let project: Option<&str> = row.get("project");

    let id = Uuid::parse_str(id_str)?;
    // AGE lists cast to text as JSON arrays: ["H1","H2"] or []
    let section_path: Vec<String> = serde_json::from_str(section_path_str).unwrap_or_default();
    let parent_id = parent_id_str.and_then(|s| Uuid::parse_str(s).ok());

    Ok(DocumentChunk {
        id,
        document_path: document_path.to_owned(),
        section_path,
        content: content.to_owned(),
        parent_id,
        project: project.map(str::to_owned),
    })
}

// ---------------------------------------------------------------------------
// AGE query helpers
// ---------------------------------------------------------------------------

/// Evidence-mass constant k for C-coupling (spec Mimir.Beta CCoupling).
/// Each GROUNDS edge of weight w contributes α += k·w as a pseudo-observation.
const EVIDENCE_MASS_K: f64 = 1.0;

/// SQL fragment for returning all Belief scalar properties cast to TEXT.
const BELIEF_RETURN_COLUMNS: &str = r#"AS (
  id             text,
  content        text,
  probability    text,
  confidence     text,
  alpha          text,
  beta           text,
  alpha0         text,
  beta0          text,
  created_at     text,
  last_activated_at text,
  memory_type    text,
  project        text
)"#;

/// SQL fragment for returning all Pattern scalar properties cast to TEXT.
const PATTERN_RETURN_COLUMNS: &str = r#"AS (
  id               text,
  situation        text,
  approach         text,
  activation_count text,
  success_rate     text,
  created_at       text,
  project          text
)"#;

/// SQL fragment for returning all DocumentChunk scalar properties cast to TEXT.
const CHUNK_RETURN_COLUMNS: &str = r#"AS (
  id            text,
  document_path text,
  section_path  text,
  content       text,
  parent_id     text,
  project       text
)"#;

// ---------------------------------------------------------------------------
// AgeStore
// ---------------------------------------------------------------------------

pub struct AgeStore {
    encoder: String,
    dimension: Option<i32>,
    client: Arc<Mutex<Client>>,
    /// AGE graph name — equals the PostgreSQL database name from config.
    graph_name: String,
}

impl AgeStore {
    pub(crate) async fn retrieval_client(&self) -> tokio::sync::MutexGuard<'_, Client> {
        self.client.lock().await
    }

    pub(crate) async fn connection_is_closed(&self) -> bool {
        self.client.lock().await.is_closed()
    }

    pub(crate) async fn reconnect_if_closed(
        &self,
        cfg: &crate::config::DatabaseConfig,
    ) -> Result<()> {
        let mut client = self.client.lock().await;
        if client.is_closed() {
            *client = crate::db::connect(cfg).await?;
        }
        Ok(())
    }

    /// Construct a new store. `graph_name` must consist solely of ASCII
    /// alphanumeric characters and underscores — it is interpolated directly
    /// into SQL strings (as the `cypher('{g}', …)` graph-name argument) and
    /// cannot be parameterized. The validation here makes that invariant a
    /// type-level guarantee rather than a config-discipline assumption.
    pub fn new(client: Client, graph_name: String) -> Result<Self> {
        anyhow::ensure!(
            !graph_name.is_empty()
                && graph_name
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_'),
            "graph_name must be non-empty and contain only ASCII alphanumeric/underscore characters: {:?}",
            graph_name
        );
        Ok(Self {
            encoder: "external".to_owned(),
            dimension: None,
            client: Arc::new(Mutex::new(client)),
            graph_name,
        })
    }

    // -----------------------------------------------------------------------
    // Beliefs
    // -----------------------------------------------------------------------

    pub async fn insert_belief(&self, belief: &Belief) -> Result<Belief> {
        self.insert_belief_with_provenance(belief, None).await
    }

    pub async fn insert_belief_with_provenance(
        &self,
        belief: &Belief,
        provenance: Option<&crate::learning::IndependentProvenance>,
    ) -> Result<Belief> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let mut belief = belief.clone();
        belief.id = tx.query_one("SELECT gen_random_uuid()", &[]).await?.get(0);
        self.insert_belief_on(tx.client(), &belief, provenance)
            .await?;
        tx.commit().await?;
        Ok(belief)
    }

    async fn insert_belief_on(
        &self,
        client: &Client,
        belief: &Belief,
        provenance: Option<&crate::learning::IndependentProvenance>,
    ) -> Result<()> {
        let g = &self.graph_name;
        let id = belief.id.to_string();
        let probability = belief.probability.value();
        let confidence = belief.confidence.value();
        let alpha = belief.alpha;
        let beta = belief.beta;
        let alpha0 = belief.alpha0;
        let beta0 = belief.beta0;
        ensure_finite(
            "insert_belief",
            &[
                ("alpha", alpha),
                ("beta", beta),
                ("alpha0", alpha0),
                ("beta0", beta0),
            ],
        )?;
        let created_at = belief.created_at.to_rfc3339();
        let last_activated_at = belief.last_activated_at.to_rfc3339();
        let memory_type = belief.memory_type.as_str();

        let project_prop = match &belief.project {
            Some(p) => format!(r#", "project": "{}""#, json_esc(p)),
            None => String::new(),
        };
        let origin_prop = provenance.map_or_else(String::new, |source| {
            format!(
                r#", "origin_basis": "{}", "origin_reference": "{}""#,
                source.basis.as_str(),
                json_esc(&source.reference)
            )
        });
        let agtype_json = format!(
            r#"{{"id": "{id}", "content": "{}", "created_at": "{created_at}", "last_activated_at": "{last_activated_at}", "memory_type": "{memory_type}"{project_prop}{origin_prop}}}"#,
            json_esc(&belief.content)
        );

        let stmt = format!("age_ins_{}", belief.id.simple());
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT * FROM ag_catalog.cypher('{g}', $$ \
             CREATE (n:Belief {{id: $id, content: $content, \
             probability: {probability}, confidence: {confidence}, \
             alpha: {alpha}, beta: {beta}, alpha0: {alpha0}, beta0: {beta0}, \
             created_at: $created_at, last_activated_at: $last_activated_at, \
             memory_type: $memory_type{}{} }}) \
             RETURN n.id $$, $1) AS (id ag_catalog.agtype)",
            if belief.project.is_some() {
                ", project: $project"
            } else {
                ""
            },
            if provenance.is_some() {
                ", origin_basis: $origin_basis, origin_reference: $origin_reference"
            } else {
                ""
            },
        );

        age_execute(client, &stmt, &prepare, &agtype_json).await?;
        Self::sync_search(client).await
    }

    /// Publish one prepared belief with its vector and source reference. The
    /// source is checked again while the same lock protects document changes.
    pub(crate) async fn publish_supported_belief(
        &self,
        mut belief: Belief,
        provenance: Option<&crate::learning::IndependentProvenance>,
        embedding: &[f32],
        passage_id: Uuid,
    ) -> Result<Belief> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        belief.id = tx.query_one("SELECT gen_random_uuid()", &[]).await?.get(0);
        self.insert_belief_on(tx.client(), &belief, provenance)
            .await?;
        self.publish_belief_material_on(
            tx.client(),
            belief.id,
            belief.project.as_deref(),
            &belief.content,
            embedding,
            passage_id,
        )
        .await?;
        tx.commit().await?;
        Ok(belief)
    }

    async fn publish_belief_material_on(
        &self,
        client: &Client,
        belief_id: Uuid,
        project: Option<&str>,
        encoded_text: &str,
        embedding: &[f32],
        passage_id: Uuid,
    ) -> Result<()> {
        use crate::validation::{Code, Refusal, Segment};
        let refused = |code, message: &str| {
            Refusal::invalid(
                code,
                vec![Segment::Key("supporting_passage_id".into())],
                message,
            )
        };
        ensure!(crate::usable_cosine_vector(embedding),
            "The embedding is empty or contains invalid numbers. No belief was saved; correct the embedding provider before retrying.");
        let passage = self.get_chunk_by_id_on(client, passage_id).await?
            .ok_or_else(|| refused(Code::MissingReference, "The selected supporting passage is no longer indexed. Use query_document to find a supporting passage and resubmit its existing id. No belief was saved."))?;
        if passage.content.trim().is_empty() {
            return Err(refused(Code::MissingEvidence, "The selected passage is empty. Select an indexed passage containing the supporting text and resubmit.").into());
        }
        if let (Some(project), Some(source_project)) = (project, passage.project.as_deref()) {
            if project != source_project {
                return Err(refused(Code::UnsupportedCombination, "The selected passage belongs to a different project. Select a passage visible in the belief's project and resubmit.").into());
            }
        }
        let indexed: bool = client
            .query_one(
                "SELECT EXISTS(SELECT 1 FROM public.chunk_embeddings WHERE chunk_id=$1)",
                &[&passage_id],
            )
            .await?
            .get(0);
        if !indexed {
            return Err(refused(Code::MissingEvidence, "The selected passage has no indexed embedding. Reload its document before resubmitting; no belief was saved.").into());
        }
        let current = self
            .get_belief_on(client, belief_id)
            .await?
            .context("Belief disappeared during publication")?;
        ensure!(
            current.content == encoded_text,
            "Belief changed during publication."
        );
        self.write_vector(client, belief_id, encoded_text, embedding)
            .await?;
        // A cited source is recorded without inventing numerical evidence.
        // Zero mass leaves both the supplied probability and later recomputation unchanged.
        let source = passage_id.to_string();
        let target = belief_id.to_string();
        let graph = &self.graph_name;
        let rows = client.query(&format!("SELECT id::text FROM ag_catalog.cypher('{graph}', $$ MATCH (c:DocumentChunk {{id:'{source}'}}), (b:Belief {{id:'{target}'}}) CREATE (c)-[:GROUNDS {{weight:0.0}}]->(b) RETURN c.id $$) AS (id ag_catalog.agtype)"), &[]).await?;
        ensure!(rows.len() == 1, "The supporting passage changed during publication. No belief was saved; find its current id and retry.");
        Ok(())
    }

    /// Delete a belief and all its edges by ID. Returns true if found and deleted.
    pub async fn delete_belief(&self, id: Uuid) -> Result<bool> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let deleted = self.delete_belief_in(&tx, id).await?;
        tx.commit().await?;
        Ok(deleted)
    }

    async fn delete_belief_in(
        &self,
        tx: &tokio_postgres::Transaction<'_>,
        id: Uuid,
    ) -> Result<bool> {
        let g = &self.graph_name;
        let id_str = id.to_string();
        let exists = tx.query(&format!("SELECT id::text FROM ag_catalog.cypher('{g}', $$ MATCH (n:Belief {{id:'{id_str}'}}) RETURN n.id $$) AS (id ag_catalog.agtype)"), &[]).await?;
        if exists.is_empty() {
            return Ok(false);
        }
        let children = tx.query(&format!("SELECT id::text FROM ag_catalog.cypher('{g}', $$ MATCH (a:Belief {{id:'{id_str}'}})-[r]->(b:Belief) RETURN b.id $$) AS (id ag_catalog.agtype)"), &[]).await?;
        let affected: std::collections::HashSet<Uuid> = children
            .iter()
            .map(|row| Uuid::parse_str(row.get::<_, &str>(0)))
            .collect::<std::result::Result<_, _>>()?;
        tx.execute(
            "UPDATE mimir_review_candidates SET retired=true WHERE node_id=$1",
            &[&id],
        )
        .await?;
        let sql = format!(
            r#"SELECT * FROM ag_catalog.cypher('{g}', $$
  MATCH (n:Belief {{id: '{id_str}'}})
  DETACH DELETE n
  RETURN 1
$$) AS (ok ag_catalog.agtype)"#
        );
        tx.query(&sql, &[]).await?;
        tx.execute(
            "DELETE FROM public.belief_embeddings WHERE belief_id=$1",
            &[&id],
        )
        .await?;
        Self::sync_search(tx.client()).await?;
        self.recompute_learning(tx, None, affected).await?;
        Ok(true)
    }

    pub(crate) async fn sweep_defeated(
        &self,
        project: Option<&str>,
        threshold: Probability,
        grace_hours: f64,
    ) -> Result<usize> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let edges = match project {
            Some(project) => {
                self.get_defeats_with_timestamps_by_project_on(tx.client(), project)
                    .await?
            }
            None => self.get_defeats_with_timestamps_on(tx.client()).await?,
        };
        if edges.is_empty() {
            return Ok(0);
        }
        let beliefs = match project {
            Some(project) => {
                self.list_beliefs_by_project_on(tx.client(), project)
                    .await?
            }
            None => self.list_beliefs_on(tx.client()).await?,
        };
        let beliefs = beliefs
            .into_iter()
            .map(|belief| (belief.id, belief))
            .collect();
        let now = chrono::Utc::now();
        let grace = retention_duration(grace_hours)?;
        let candidates = crate::inference::InferenceEngine::new().find_expired_defeated(
            &edges,
            &beliefs,
            now,
            threshold.value(),
            grace,
        );
        let mut deleted = 0;
        for id in candidates {
            deleted += usize::from(self.delete_belief_in(&tx, id).await?);
        }
        tx.commit().await?;
        Ok(deleted)
    }

    /// Delete all beliefs (and their edges) tagged with the given project.
    /// Returns the number of beliefs deleted.
    pub async fn delete_project(&self, project: &str) -> Result<usize> {
        Ok(self.delete_project_complete(project).await?.0)
    }

    pub(crate) async fn delete_project_complete(&self, project: &str) -> Result<(usize, usize)> {
        let g = &self.graph_name;
        let agtype_json = format!(r#"{{"project": "{}"}}"#, json_esc(project));

        // Count first so we can return a meaningful number.
        // UUID-derived names avoid collision on connection reuse (PREPARE is session-scoped).
        let stmt_count = format!("age_delproj_count_{}", Uuid::new_v4().simple());
        let prepare_count = format!(
            "PREPARE {stmt_count}(agtype) AS SELECT id::text \
             FROM ag_catalog.cypher('{g}', $$ \
             MATCH (n:Belief) WHERE n.project = $project RETURN n.id \
             $$, $1) AS (id agtype)"
        );
        let exec_count = format!("EXECUTE {stmt_count}('{}')", sql_esc(&agtype_json));

        let mut connection = self.client.lock().await;
        let tx = locked_learning_transaction(&mut connection).await?;
        let client = tx.client();
        client.simple_query(&prepare_count).await?;
        let msgs = client.simple_query(&exec_count).await;
        let _ = client
            .simple_query(&format!("DEALLOCATE {stmt_count}"))
            .await;
        let msgs = msgs?;

        let count = msgs
            .iter()
            .filter(|m| matches!(m, tokio_postgres::SimpleQueryMessage::Row(_)))
            .count();
        let ids: Vec<Uuid> = msgs
            .iter()
            .filter_map(|m| {
                if let tokio_postgres::SimpleQueryMessage::Row(row) = m {
                    row.get(0).and_then(|s| Uuid::parse_str(s).ok())
                } else {
                    None
                }
            })
            .collect();

        let chunks = self.get_chunk_ids_by_project_on(client, project).await?;
        let mut affected = HashSet::new();
        if !ids.is_empty() {
            let deleted = ids
                .iter()
                .map(|id| format!("'{id}'"))
                .collect::<Vec<_>>()
                .join(",");
            let rows = client
                .query(
                    &format!(
                        "SELECT id::text FROM ag_catalog.cypher('{g}', $$ \
                 MATCH (a:Belief)-[r]->(b:Belief) \
                 WHERE a.id IN [{deleted}] AND NOT (b.id IN [{deleted}]) \
                   AND type(r) <> 'CONTRADICTS' AND r.weight > 0.0 \
                 RETURN DISTINCT b.id $$) AS (id ag_catalog.agtype)"
                    ),
                    &[],
                )
                .await?;
            for row in rows {
                affected.insert(Uuid::parse_str(row.get(0))?);
            }
        }

        let stmt_del = format!("age_delproj_del_{}", Uuid::new_v4().simple());
        let prepare_del = format!(
            "PREPARE {stmt_del}(agtype) AS SELECT * \
             FROM ag_catalog.cypher('{g}', $$ \
             MATCH (n:Belief) WHERE n.project = $project DETACH DELETE n RETURN 1 \
             $$, $1) AS (ok agtype)"
        );
        age_execute(client, &stmt_del, &prepare_del, &agtype_json).await?;
        Self::sync_search(client).await?;

        // Also purge Pattern nodes tagged with the same project.
        let stmt_pat = format!("age_delproj_pat_{}", Uuid::new_v4().simple());
        let prepare_pat = format!(
            "PREPARE {stmt_pat}(agtype) AS SELECT * \
             FROM ag_catalog.cypher('{g}', $$ \
             MATCH (p:Pattern) WHERE p.project = $project DETACH DELETE p RETURN 1 \
             $$, $1) AS (ok agtype)"
        );
        age_execute(client, &stmt_pat, &prepare_pat, &agtype_json).await?;
        client
            .execute(
                "DELETE FROM public.belief_embeddings WHERE belief_id = ANY($1)",
                &[&ids],
            )
            .await?;
        affected.extend(
            self.detach_document_chunks_on(client, &chunks, true)
                .await?,
        );
        self.delete_chunk_embeddings_on(client, &chunks).await?;
        client
            .execute(
                "DELETE FROM mimir_experiences WHERE project=$1",
                &[&project],
            )
            .await?;
        self.recompute_learning(&tx, None, affected).await?;
        tx.commit().await?;
        Ok((count, chunks.len()))
    }

    pub async fn get_belief(&self, id: Uuid) -> Result<Option<Belief>> {
        let client = self.client.lock().await;
        self.get_belief_on(&client, id).await
    }

    async fn get_belief_on(&self, client: &Client, id: Uuid) -> Result<Option<Belief>> {
        let g = &self.graph_name;
        let id_str = id.to_string();
        let sql = format!(
            r#"SELECT
  id::text,
  content::text,
  probability::text,
  confidence::text,
  alpha::text,
  beta::text,
  alpha0::text,
  beta0::text,
  created_at::text,
  last_activated_at::text,
  memory_type::text,
  project::text
FROM ag_catalog.cypher('{g}', $$
  MATCH (n:Belief {{id: '{id_str}'}})
  RETURN n.id, n.content, n.probability, n.confidence, n.alpha, n.beta, n.alpha0, n.beta0, n.created_at, n.last_activated_at, n.memory_type, n.project
$$) {BELIEF_RETURN_COLUMNS}"#
        );

        let rows = client.query(&sql, &[]).await?;
        if rows.is_empty() {
            return Ok(None);
        }
        Ok(Some(belief_from_row(&rows[0])?))
    }

    /// Persist a Phase-3 Beta posterior `(alpha, beta)` and refresh the cached
    /// scalars derived from it (probability = mean = α/(α+β), confidence =
    /// strength-derived). The Beta pair is the durable source of truth; the
    /// scalars are kept in sync so legacy readers stay correct.
    ///
    /// Spec: Mimir.Beta — belief evidence state is written ONLY via the Beta
    /// posterior (store-load-round-trip). The pre-Phase-3 scalar setters
    /// `update_belief_probability` / `update_belief_confidence` are RETIRED
    /// (spec Mimir.Graph: "RETIRED SCALAR SETTERS"); this is their replacement.
    /// Build the SET-Cypher for one Beta write, validating finiteness and
    /// deriving the cached (mean, confidence) from (α, β).
    fn update_belief_beta_sql(&self, id: Uuid, alpha: f64, beta: f64) -> Result<String> {
        let g = &self.graph_name;
        let id_str = id.to_string();
        ensure_finite("update_belief_beta", &[("alpha", alpha), ("beta", beta)])?;
        // Derive the cached (mean, confidence) from (α, β) via the canonical
        // mapping (spec Mimir.Beta).
        let (mean, conf) = crate::graph::beta_to_pc(alpha, beta);
        Ok(format!(
            r#"SELECT * FROM ag_catalog.cypher('{g}', $$
  MATCH (n:Belief {{id: '{id_str}'}})
  SET n.alpha = {alpha}, n.beta = {beta}, n.probability = {mean}, n.confidence = {conf}
  RETURN n.id
$$) AS (id ag_catalog.agtype)"#
        ))
    }

    pub async fn update_belief_beta(&self, id: Uuid, alpha: f64, beta: f64) -> Result<()> {
        self.update_beliefs_beta(&[(id, alpha, beta)]).await
    }

    /// Persist a batch of Beta posteriors ATOMICALLY: all writes commit in a
    /// single transaction or none do (spec Mimir.Beta: belief state is written
    /// only via the Beta posterior; a propagation/decay sweep must not leave the
    /// graph half-updated). Used by propagate_from and decay_beliefs.
    pub async fn update_beliefs_beta(&self, updates: &[(Uuid, f64, f64)]) -> Result<()> {
        if updates.is_empty() {
            return Ok(());
        }
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        self.update_beliefs_beta_on(tx.client(), updates).await?;
        tx.commit().await?;
        Ok(())
    }

    async fn update_beliefs_beta_on(
        &self,
        client: &Client,
        updates: &[(Uuid, f64, f64)],
    ) -> Result<()> {
        if updates.is_empty() {
            return Ok(());
        }
        // Build all statements first so a finiteness/derivation error aborts
        // before any write is issued.
        let mut stmts = Vec::with_capacity(updates.len());
        for &(id, alpha, beta) in updates {
            stmts.push((id, self.update_belief_beta_sql(id, alpha, beta)?));
        }
        for (id, sql) in &stmts {
            let rows = client.query(sql, &[]).await?;
            if rows.is_empty() {
                // Belief missing — roll the whole sweep back.
                bail!("belief {} not found", id);
            }
        }
        Self::sync_search(client).await
    }

    async fn sync_search(client: &Client) -> Result<()> {
        client
            .query_one("SELECT public.mimir_sync_search()", &[])
            .await?;
        Ok(())
    }

    // A pre-upgrade session may still write via AGE. Never use a projection
    // with a missing, deleted or replaced graph tuple in this snapshot.
    pub(crate) async fn projection_current(client: &Client) -> Result<bool> {
        Ok(client
            .query_one(
                "SELECT NOT EXISTS (SELECT FROM public.mimir_vertices v
            FULL JOIN public.mimir_search s USING(vertex)
            WHERE s.location IS DISTINCT FROM v.location OR s.version IS DISTINCT FROM v.version)",
                &[],
            )
            .await?
            .get(0))
    }

    // Stream one snapshot in graph order. Compute the same pgvector distance
    // while reading each admitted row, then release the text immediately.
    pub(crate) async fn search_entries(
        &self,
        client: &Client,
        project: Option<&str>,
        retired: &HashSet<Uuid>,
        terms: &[&str],
        query: Option<&[f32]>,
    ) -> Result<Vec<crate::SearchEntry>> {
        use futures_util::TryStreamExt;
        let ids: Vec<_> = retired.iter().copied().collect();
        let dims = query.map(|v| v.len() as i32);
        let vector = query.map(|v| Vector::from(v.to_vec()));
        let params: [&(dyn tokio_postgres::types::ToSql + Sync); 5] =
            [&project, &ids, &self.encoder, &dims, &vector];
        let stream = client
            .query_raw(
                "SELECT s.belief_id,content,memory_type,alpha,beta,
            CASE WHEN alpha IS NULL OR beta IS NULL THEN properties->>'probability' END,
            CASE WHEN alpha IS NULL OR beta IS NULL THEN properties->>'confidence' END,
            b.distance
            FROM public.mimir_search s LEFT JOIN LATERAL (
                SELECT embedding <=> $5 AS distance FROM public.belief_embeddings
                WHERE belief_id=s.belief_id AND encoder_revision=$3 AND verified_dims=$4
                  AND input_digest=s.digest OFFSET 0
            ) b ON true
            WHERE ($1::text IS NULL OR project IS NULL OR project=$1)
            AND memory_type IS DISTINCT FROM 'working' AND NOT s.belief_id=ANY($2)
            ORDER BY location",
                params,
            )
            .await?;
        tokio::pin!(stream);
        let mut entries = Vec::new();
        while let Some(r) = stream.try_next().await? {
            let (a, b) = (
                r.try_get::<_, Option<f64>>(3)?,
                r.try_get::<_, Option<f64>>(4)?,
            );
            let (alpha, beta) = match (a, b) {
                (Some(x), Some(y)) => (x, y),
                _ => {
                    let (x, y) = crate::graph::prior_from(
                        r.try_get::<_, &str>(5)?.parse()?,
                        r.try_get::<_, &str>(6)?.parse()?,
                    );
                    (a.unwrap_or(x), b.unwrap_or(y))
                }
            };
            entries.push(crate::SearchEntry {
                id: r.try_get(0)?,
                hits: crate::SearchEntry::hits(r.try_get(1)?, terms),
                distance: r.try_get(7)?,
                memory_type: r
                    .try_get::<_, Option<&str>>(2)?
                    .and_then(|t| t.parse().ok())
                    .unwrap_or_default(),
                probability: Probability::new(crate::graph::beta_mean(alpha, beta))?,
            });
        }
        Ok(entries)
    }

    pub(crate) async fn hydrate(client: &Client, ids: &[Uuid]) -> Result<Vec<Belief>> {
        let rows=client.query("SELECT belief_id::text AS id,content,
            properties->>'probability' AS probability,properties->>'confidence' AS confidence,
            properties->>'alpha' AS alpha,properties->>'beta' AS beta,
            properties->>'alpha0' AS alpha0,properties->>'beta0' AS beta0,
            properties->>'created_at' AS created_at,properties->>'last_activated_at' AS last_activated_at,
            memory_type,project FROM unnest($1::uuid[]) WITH ORDINALITY t(owner,pos)
            JOIN public.mimir_search ON belief_id=owner ORDER BY pos",&[&ids]).await?;
        ensure!(rows.len() == ids.len(), "inconsistent search projection");
        rows.iter().map(belief_from_row).collect()
    }

    #[cfg(test)]
    async fn rank_projection(
        &self,
        client: &Client,
        query: &[f32],
        ids: &[Uuid],
    ) -> Result<Vec<Uuid>> {
        let mut rows = self
            .search_entries(client, None, &HashSet::new(), &[], Some(query))
            .await?;
        rows.retain(|row| ids.contains(&row.id));
        Ok(crate::SearchEntry::ranked(&rows))
    }

    pub async fn list_beliefs(&self) -> Result<Vec<Belief>> {
        let client = self.client.lock().await;
        self.list_beliefs_on(&client).await
    }

    /// Only the existence of an eligible row crosses the provider boundary.
    pub(crate) async fn has_eligible_on(
        &self,
        client: &Client,
        project: Option<&str>,
        superseded: &HashSet<Uuid>,
    ) -> Result<bool> {
        // One current row is sufficient to authorize provider work.
        // Only a negative answer needs a check for unprojected vertices.
        let excluded: Vec<_> = superseded.iter().copied().collect();
        let found: bool = client
            .query_one(
                "SELECT EXISTS(SELECT FROM public.mimir_search s
            CROSS JOIN LATERAL (SELECT version,location FROM public.mimir_vertices
               WHERE vertex=s.vertex OFFSET 0) v
            WHERE ($1::text IS NULL OR s.project IS NULL OR s.project=$1)
            AND s.memory_type IS DISTINCT FROM 'working' AND NOT s.belief_id=ANY($2)
            AND s.version=v.version AND s.location=v.location)",
                &[&project, &excluded],
            )
            .await?
            .get(0);
        if found || Self::projection_current(client).await? {
            return Ok(found);
        }
        let sql = format!(
            "SELECT EXISTS (SELECT 1 FROM ag_catalog.cypher('{}', $$
          MATCH (n:Belief) RETURN n.id, n.project, n.memory_type
          $$) AS (id text, project text, memory_type text)
          WHERE ($1::text IS NULL OR project IS NULL OR project=$1)
            AND memory_type IS DISTINCT FROM 'working'
            AND NOT (id::uuid=ANY($2)))",
            self.graph_name
        );
        Ok(client.query_one(&sql, &[&project, &excluded]).await?.get(0))
    }

    pub(crate) async fn list_beliefs_on(&self, client: &Client) -> Result<Vec<Belief>> {
        let g = &self.graph_name;
        let sql = format!(
            r#"SELECT
  id::text,
  content::text,
  probability::text,
  confidence::text,
  alpha::text,
  beta::text,
  alpha0::text,
  beta0::text,
  created_at::text,
  last_activated_at::text,
  memory_type::text,
  project::text
FROM ag_catalog.cypher('{g}', $$
  MATCH (n:Belief)
  RETURN n.id, n.content, n.probability, n.confidence, n.alpha, n.beta, n.alpha0, n.beta0, n.created_at, n.last_activated_at, n.memory_type, n.project
$$) {BELIEF_RETURN_COLUMNS}"#
        );

        let rows = client.query(&sql, &[]).await?;
        let mut beliefs = Vec::with_capacity(rows.len());
        for row in &rows {
            beliefs.push(belief_from_row(row)?);
        }
        Ok(beliefs)
    }

    /// Like `list_beliefs`, but scoped to a project: returns beliefs whose
    /// `project` matches, plus untagged beliefs (`project` unset), which are
    /// treated as global and always included alongside any project's beliefs.
    pub async fn list_beliefs_by_project(&self, project: &str) -> Result<Vec<Belief>> {
        let client = self.client.lock().await;
        self.list_beliefs_by_project_on(&client, project).await
    }

    pub(crate) async fn list_beliefs_by_project_on(
        &self,
        client: &Client,
        project: &str,
    ) -> Result<Vec<Belief>> {
        let g = &self.graph_name;
        let agtype_json = format!(r#"{{"project": "{}"}}"#, json_esc(project));
        let stmt = format!("age_list_beliefs_proj_{}", Uuid::new_v4().simple());
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT \
             id::text, content::text, probability::text, confidence::text, \
             alpha::text, beta::text, alpha0::text, beta0::text, \
             created_at::text, last_activated_at::text, memory_type::text, project::text \
             FROM ag_catalog.cypher('{g}', $$ \
             MATCH (n:Belief) WHERE n.project = $project OR n.project IS NULL \
             RETURN n.id, n.content, n.probability, n.confidence, n.alpha, n.beta, n.alpha0, n.beta0, n.created_at, n.last_activated_at, n.memory_type, n.project \
             $$, $1) {BELIEF_RETURN_COLUMNS}"
        );

        let rows = age_query_rows(client, &stmt, &prepare, &agtype_json).await?;
        let mut beliefs = Vec::with_capacity(rows.len());
        for row in &rows {
            beliefs.push(belief_from_simple_row(row)?);
        }
        Ok(beliefs)
    }

    /// Alias for `list_beliefs` — returns all beliefs for time-decay processing.
    pub async fn get_all_beliefs_for_decay(&self) -> Result<Vec<Belief>> {
        self.list_beliefs().await
    }

    /// Count all Belief vertices. Used by `stats`.
    pub async fn count_beliefs(&self) -> Result<usize> {
        self.count_vertices(&*self.client.lock().await, VertexLabel::Belief)
            .await
    }

    /// Count all Pattern vertices. Used by `stats`.
    pub async fn count_patterns(&self) -> Result<usize> {
        self.count_vertices(&*self.client.lock().await, VertexLabel::Pattern)
            .await
    }

    async fn count_vertices(&self, client: &Client, label: VertexLabel) -> Result<usize> {
        let g = &self.graph_name;
        let label = label.label();
        let sql = format!(
            r#"SELECT n::text
FROM ag_catalog.cypher('{g}', $$
  MATCH (n:{label})
  RETURN count(*) AS n
$$) AS (n ag_catalog.agtype)"#
        );
        let rows = client.query(&sql, &[]).await?;
        if rows.is_empty() {
            return Ok(0);
        }
        let s: &str = rows[0].get("n");
        Ok(s.parse()?)
    }

    /// Count edges per label. Returns (supports, defeats, causes, contradicts).
    /// CONTRADICTS edges are stored bidirectionally, so the returned value is
    /// the raw directed-edge count (logical pairs × 2).
    pub async fn count_edges(&self) -> Result<(usize, usize, usize, usize)> {
        self.edge_counts_on(&*self.client.lock().await).await
    }

    async fn edge_counts_on(&self, client: &Client) -> Result<(usize, usize, usize, usize)> {
        let supports = self
            .count_edges_by_label(client, EdgeLabel::Supports)
            .await?;
        let defeats = self
            .count_edges_by_label(client, EdgeLabel::Defeats)
            .await?;
        let causes = self.count_edges_by_label(client, EdgeLabel::Causes).await?;
        let contradicts = self
            .count_edges_by_label(client, EdgeLabel::Contradicts)
            .await?;
        Ok((supports, defeats, causes, contradicts))
    }

    async fn count_edges_by_label(&self, client: &Client, label: EdgeLabel) -> Result<usize> {
        let g = &self.graph_name;
        let label = label.label();
        let sql = format!(
            r#"SELECT n::text
FROM ag_catalog.cypher('{g}', $$
  MATCH ()-[:{label}]->()
  RETURN count(*) AS n
$$) AS (n ag_catalog.agtype)"#
        );
        let rows = client.query(&sql, &[]).await?;
        if rows.is_empty() {
            return Ok(0);
        }
        let s: &str = rows[0].get("n");
        Ok(s.parse()?)
    }

    /// One public statistics response must describe a single committed graph.
    pub(crate) async fn stats(&self) -> Result<crate::MimirStats> {
        let mut client = self.client.lock().await;
        let tx = client
            .build_transaction()
            .read_only(true)
            .isolation_level(tokio_postgres::IsolationLevel::RepeatableRead)
            .start()
            .await?;
        let beliefs = self
            .count_vertices(tx.client(), VertexLabel::Belief)
            .await?;
        let patterns = self
            .count_vertices(tx.client(), VertexLabel::Pattern)
            .await?;
        let (supports, defeats, causes, contradicts) = self.edge_counts_on(tx.client()).await?;
        tx.commit().await?;
        Ok(crate::MimirStats {
            beliefs,
            patterns,
            supports,
            defeats,
            causes,
            contradicts,
        })
    }

    /// Returns each defeat and when its link was recorded. Legacy links use the epoch.
    pub async fn get_defeats_with_timestamps(
        &self,
    ) -> Result<Vec<(Uuid, Uuid, chrono::DateTime<chrono::Utc>)>> {
        let client = self.client.lock().await;
        self.get_defeats_with_timestamps_on(&client).await
    }

    async fn get_defeats_with_timestamps_on(
        &self,
        client: &Client,
    ) -> Result<Vec<(Uuid, Uuid, chrono::DateTime<chrono::Utc>)>> {
        let g = &self.graph_name;
        let sql = format!(
            r#"SELECT defeater_id::text, defeated_id::text, defeat_recorded_at::text
FROM ag_catalog.cypher('{g}', $$
  MATCH (a:Belief)-[r:DEFEATS]->(b:Belief)
  RETURN a.id, b.id, coalesce(r.recorded_at, '1970-01-01T00:00:00Z')
$$) AS (defeater_id ag_catalog.agtype, defeated_id ag_catalog.agtype, defeat_recorded_at ag_catalog.agtype)"#
        );
        let rows = client.query(&sql, &[]).await?;
        let mut triples = Vec::with_capacity(rows.len());
        for row in &rows {
            let defeater_id = Uuid::parse_str(row.get::<_, &str>("defeater_id"))?;
            let defeated_id = Uuid::parse_str(row.get::<_, &str>("defeated_id"))?;
            let created_at_str: &str = row.get("defeat_recorded_at");
            let defeat_recorded_at =
                DateTime::parse_from_rfc3339(created_at_str)?.with_timezone(&chrono::Utc);
            triples.push((defeater_id, defeated_id, defeat_recorded_at));
        }
        Ok(triples)
    }

    /// Like `get_defeats_with_timestamps`, scoped to a project: only edges
    /// where both endpoints match the project (or are untagged/global) are
    /// returned, matching `list_beliefs_by_project`'s inclusion semantics.
    pub async fn get_defeats_with_timestamps_by_project(
        &self,
        project: &str,
    ) -> Result<Vec<(Uuid, Uuid, chrono::DateTime<chrono::Utc>)>> {
        let client = self.client.lock().await;
        self.get_defeats_with_timestamps_by_project_on(&client, project)
            .await
    }

    async fn get_defeats_with_timestamps_by_project_on(
        &self,
        client: &Client,
        project: &str,
    ) -> Result<Vec<(Uuid, Uuid, chrono::DateTime<chrono::Utc>)>> {
        let g = &self.graph_name;
        let agtype_json = format!(r#"{{"project": "{}"}}"#, json_esc(project));
        let stmt = format!("age_defeats_ts_proj_{}", Uuid::new_v4().simple());
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT defeater_id::text, defeated_id::text, defeat_recorded_at::text \
             FROM ag_catalog.cypher('{g}', $$ \
             MATCH (a:Belief)-[r:DEFEATS]->(b:Belief) \
             WHERE (a.project = $project OR a.project IS NULL) \
               AND (b.project = $project OR b.project IS NULL) \
             RETURN a.id, b.id, coalesce(r.recorded_at, '1970-01-01T00:00:00Z') \
             $$, $1) AS (defeater_id agtype, defeated_id agtype, defeat_recorded_at agtype)"
        );

        let rows = age_query_rows(client, &stmt, &prepare, &agtype_json).await?;
        let mut triples = Vec::with_capacity(rows.len());
        for row in &rows {
            let defeater_id_raw = row
                .get("defeater_id")
                .ok_or_else(|| anyhow::anyhow!("missing column defeater_id"))?;
            let defeated_id_raw = row
                .get("defeated_id")
                .ok_or_else(|| anyhow::anyhow!("missing column defeated_id"))?;
            let created_at_raw = row
                .get("defeat_recorded_at")
                .ok_or_else(|| anyhow::anyhow!("missing column defeat_recorded_at"))?;
            let defeater_id = Uuid::parse_str(defeater_id_raw)?;
            let defeated_id = Uuid::parse_str(defeated_id_raw)?;
            let defeat_recorded_at =
                DateTime::parse_from_rfc3339(created_at_raw)?.with_timezone(&chrono::Utc);
            triples.push((defeater_id, defeated_id, defeat_recorded_at));
        }
        Ok(triples)
    }

    // -----------------------------------------------------------------------
    // Patterns
    // -----------------------------------------------------------------------

    pub async fn insert_pattern(&self, pattern: &Pattern) -> Result<Pattern> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let mut pattern = pattern.clone();
        pattern.id = tx.query_one("SELECT gen_random_uuid()", &[]).await?.get(0);
        let g = &self.graph_name;
        let id = pattern.id.to_string();
        let activation_count = pattern.activation_count;
        let success_rate = pattern.success_rate.value();
        let created_at = pattern.created_at.to_rfc3339();

        let project_prop = match &pattern.project {
            Some(p) => format!(r#", "project": "{}""#, json_esc(p)),
            None => String::new(),
        };
        let project_cypher = if pattern.project.is_some() {
            ", project: $project"
        } else {
            ""
        };

        let agtype_json = format!(
            r#"{{"id": "{id}", "situation": "{}", "approach": "{}", "created_at": "{created_at}"{project_prop}}}"#,
            json_esc(&pattern.situation),
            json_esc(&pattern.approach),
        );

        let stmt = format!("age_ins_pat_{}", pattern.id.simple());
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT * FROM ag_catalog.cypher('{g}', $$ \
             CREATE (p:Pattern {{id: $id, situation: $situation, approach: $approach, \
             activation_count: {activation_count}, success_rate: {success_rate}, \
             created_at: $created_at{project_cypher}}}) \
             RETURN p.id $$, $1) AS (id ag_catalog.agtype)"
        );

        age_execute(tx.client(), &stmt, &prepare, &agtype_json).await?;
        tx.commit().await?;
        Ok(pattern)
    }

    pub async fn get_pattern(&self, id: Uuid) -> Result<Option<Pattern>> {
        let g = &self.graph_name;
        let id_str = id.to_string();
        let sql = format!(
            r#"SELECT
  id::text,
  situation::text,
  approach::text,
  activation_count::text,
  success_rate::text,
  created_at::text,
  project::text
FROM ag_catalog.cypher('{g}', $$
  MATCH (p:Pattern {{id: '{id_str}'}})
  RETURN p.id, p.situation, p.approach, p.activation_count, p.success_rate, p.created_at, p.project
$$) {PATTERN_RETURN_COLUMNS}"#
        );

        let client = self.client.lock().await;
        let rows = client.query(&sql, &[]).await?;
        if rows.is_empty() {
            return Ok(None);
        }
        Ok(Some(pattern_from_row(&rows[0])?))
    }

    /// Delete a pattern and all its edges by ID. Returns true if found and deleted.
    pub async fn delete_pattern(&self, id: Uuid) -> Result<bool> {
        let g = &self.graph_name;
        let id_str = id.to_string();
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let exists = tx.query(&format!("SELECT id::text FROM ag_catalog.cypher('{g}', $$ MATCH (p:Pattern {{id:'{id_str}'}}) RETURN p.id $$) AS (id ag_catalog.agtype)"), &[]).await?;
        if exists.is_empty() {
            return Ok(false);
        }
        tx.execute(
            "UPDATE mimir_review_candidates SET retired=true WHERE node_id=$1",
            &[&id],
        )
        .await?;
        let sql = format!(
            r#"SELECT * FROM ag_catalog.cypher('{g}', $$
  MATCH (p:Pattern {{id: '{id_str}'}})
  DETACH DELETE p
  RETURN 1
$$) AS (ok ag_catalog.agtype)"#
        );
        tx.query(&sql, &[]).await?;
        tx.commit().await?;
        Ok(true)
    }

    pub async fn list_patterns(&self) -> Result<Vec<Pattern>> {
        let g = &self.graph_name;
        let sql = format!(
            r#"SELECT
  id::text,
  situation::text,
  approach::text,
  activation_count::text,
  success_rate::text,
  created_at::text,
  project::text
FROM ag_catalog.cypher('{g}', $$
  MATCH (p:Pattern)
  RETURN p.id, p.situation, p.approach, p.activation_count, p.success_rate, p.created_at, p.project
$$) {PATTERN_RETURN_COLUMNS}"#
        );

        let client = self.client.lock().await;
        let rows = client.query(&sql, &[]).await?;
        let mut patterns = Vec::with_capacity(rows.len());
        for row in &rows {
            patterns.push(pattern_from_row(row)?);
        }
        Ok(patterns)
    }

    /// Like `list_patterns`, but scoped to a project (same `project =
    /// $project OR project IS NULL` semantics as `list_beliefs_by_project`).
    pub async fn list_patterns_by_project(&self, project: &str) -> Result<Vec<Pattern>> {
        let client = self.client.lock().await;
        self.list_patterns_by_project_on(&client, project).await
    }

    pub(crate) async fn list_patterns_by_project_on(
        &self,
        client: &Client,
        project: &str,
    ) -> Result<Vec<Pattern>> {
        let g = &self.graph_name;
        let agtype_json = format!(r#"{{"project": "{}"}}"#, json_esc(project));
        let stmt = format!("age_list_patterns_proj_{}", Uuid::new_v4().simple());
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT \
             id::text, situation::text, approach::text, activation_count::text, \
             success_rate::text, created_at::text, project::text \
             FROM ag_catalog.cypher('{g}', $$ \
             MATCH (p:Pattern) WHERE p.project = $project OR p.project IS NULL \
             RETURN p.id, p.situation, p.approach, p.activation_count, p.success_rate, p.created_at, p.project \
             $$, $1) {PATTERN_RETURN_COLUMNS}"
        );

        let rows = age_query_rows(client, &stmt, &prepare, &agtype_json).await?;
        let mut patterns = Vec::with_capacity(rows.len());
        for row in &rows {
            patterns.push(pattern_from_simple_row(row)?);
        }
        Ok(patterns)
    }

    // -----------------------------------------------------------------------
    // Edges
    // -----------------------------------------------------------------------

    pub async fn insert_edge(&self, edge: &Edge) -> Result<()> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        self.insert_edge_on(tx.client(), edge).await?;
        tx.commit().await?;
        Ok(())
    }

    pub(crate) async fn insert_edge_and_propagate(&self, edge: &Edge) -> Result<()> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        self.insert_edge_on(tx.client(), edge).await?;
        self.propagate_in(&tx, edge.from_id).await?;
        tx.commit().await?;
        Ok(())
    }

    async fn insert_edge_on(&self, client: &Client, edge: &Edge) -> Result<()> {
        let g = &self.graph_name;
        let from_id = edge.from_id.to_string();
        let to_id = edge.to_id.to_string();
        let label = edge.edge_type.as_str();
        let weight = edge.weight.value();
        let timestamp = if edge.edge_type == EdgeType::Defeats {
            format!(", recorded_at: '{}'", chrono::Utc::now().to_rfc3339())
        } else {
            String::new()
        };

        // Dynamic label in Cypher requires string interpolation.
        let sql = format!(
            r#"SELECT * FROM ag_catalog.cypher('{g}', $$
  MATCH (a:Belief {{id: '{from_id}'}}), (b:Belief {{id: '{to_id}'}})
  CREATE (a)-[r:{label} {{weight: {weight}{timestamp}}}]->(b)
  RETURN r.weight
$$) AS (weight ag_catalog.agtype)"#
        );

        let rows = client.query(&sql, &[]).await?;
        if rows.is_empty() {
            bail!(
                "insert_edge: one or both beliefs not found (from={}, to={})",
                from_id,
                to_id
            );
        }
        Ok(())
    }

    /// Insert two CONTRADICTS edges (bidirectional): from→to and to→from.
    pub async fn insert_contradicts(
        &self,
        from_id: Uuid,
        to_id: Uuid,
        weight: Probability,
    ) -> Result<()> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        self.insert_contradicts_on(tx.client(), from_id, to_id, weight)
            .await?;
        tx.commit().await?;
        Ok(())
    }

    async fn insert_contradicts_on(
        &self,
        client: &Client,
        from_id: Uuid,
        to_id: Uuid,
        weight: Probability,
    ) -> Result<()> {
        let g = &self.graph_name;
        let a = from_id.to_string();
        let b = to_id.to_string();
        let w = weight.value();

        let sql = format!(
            r#"SELECT * FROM ag_catalog.cypher('{g}', $$
  MATCH (a:Belief {{id: '{a}'}}), (b:Belief {{id: '{b}'}})
  CREATE (a)-[r1:CONTRADICTS {{weight: {w}}}]->(b)
  CREATE (b)-[r2:CONTRADICTS {{weight: {w}}}]->(a)
  RETURN r1.weight
$$) AS (weight ag_catalog.agtype)"#
        );

        let rows = client.query(&sql, &[]).await?;
        if rows.is_empty() {
            bail!(
                "insert_contradicts: one or both beliefs not found (from={}, to={})",
                a,
                b
            );
        }
        Ok(())
    }

    // -----------------------------------------------------------------------
    // Graph traversal
    // -----------------------------------------------------------------------

    /// Returns all (from_id, to_id) pairs connected by a CONTRADICTS edge.
    pub async fn get_contradiction_pairs(&self) -> Result<Vec<(Uuid, Uuid)>> {
        let g = &self.graph_name;
        let sql = format!(
            r#"SELECT from_id::text, to_id::text
FROM ag_catalog.cypher('{g}', $$
  MATCH (a:Belief)-[:CONTRADICTS]->(b:Belief)
  RETURN a.id, b.id
$$) AS (from_id ag_catalog.agtype, to_id ag_catalog.agtype)"#
        );

        let client = self.client.lock().await;
        let rows = client.query(&sql, &[]).await?;
        let mut pairs = Vec::with_capacity(rows.len());
        for row in &rows {
            let from_raw: &str = row.get("from_id");
            let to_raw: &str = row.get("to_id");
            pairs.push((Uuid::parse_str(from_raw)?, Uuid::parse_str(to_raw)?));
        }
        Ok(pairs)
    }

    /// Like `get_contradiction_pairs`, but scoped to a project: only pairs
    /// where both endpoints match the project (or are untagged/global) are
    /// returned, matching `list_beliefs_by_project`'s inclusion semantics.
    pub async fn get_contradiction_pairs_by_project(
        &self,
        project: &str,
    ) -> Result<Vec<(Uuid, Uuid)>> {
        let g = &self.graph_name;
        let agtype_json = format!(r#"{{"project": "{}"}}"#, json_esc(project));
        let stmt = format!("age_contra_pairs_proj_{}", Uuid::new_v4().simple());
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT from_id::text, to_id::text \
             FROM ag_catalog.cypher('{g}', $$ \
             MATCH (a:Belief)-[:CONTRADICTS]->(b:Belief) \
             WHERE (a.project = $project OR a.project IS NULL) \
               AND (b.project = $project OR b.project IS NULL) \
             RETURN a.id, b.id \
             $$, $1) AS (from_id agtype, to_id agtype)"
        );

        let client = self.client.lock().await;
        let rows = age_query_rows(&client, &stmt, &prepare, &agtype_json).await?;
        let mut pairs = Vec::with_capacity(rows.len());
        for row in &rows {
            let from_raw = row
                .get("from_id")
                .ok_or_else(|| anyhow::anyhow!("missing column from_id"))?;
            let to_raw = row
                .get("to_id")
                .ok_or_else(|| anyhow::anyhow!("missing column to_id"))?;
            pairs.push((Uuid::parse_str(from_raw)?, Uuid::parse_str(to_raw)?));
        }
        Ok(pairs)
    }

    /// Returns all edges (from_id, to_id, label, weight) between any two beliefs
    /// in the provided set of IDs. Used to load the subgraph for propagation.
    pub async fn get_edges_among(
        &self,
        ids: &[Uuid],
    ) -> Result<Vec<(Uuid, Uuid, EdgeType, Probability)>> {
        if ids.is_empty() {
            return Ok(vec![]);
        }

        let g = &self.graph_name;
        // Build a Cypher list literal: ['id1', 'id2', ...]
        let id_list = ids
            .iter()
            .map(|id| format!("'{}'", id))
            .collect::<Vec<_>>()
            .join(", ");

        let sql = format!(
            r#"SELECT from_id::text, to_id::text, label::text, weight::text
FROM ag_catalog.cypher('{g}', $$
  MATCH (a:Belief)-[r]->(b:Belief)
  WHERE a.id IN [{id_list}]
  AND   b.id IN [{id_list}]
  RETURN a.id, b.id, type(r), r.weight
$$) AS (from_id ag_catalog.agtype, to_id ag_catalog.agtype, label ag_catalog.agtype, weight ag_catalog.agtype)"#
        );

        let client = self.client.lock().await;
        let rows = client.query(&sql, &[]).await?;
        let mut edges = Vec::with_capacity(rows.len());
        for row in &rows {
            let from_raw: &str = row.get("from_id");
            let to_raw: &str = row.get("to_id");
            let label_raw: &str = row.get("label");
            let weight_raw: &str = row.get("weight");

            let from_id = Uuid::parse_str(from_raw)?;
            let to_id = Uuid::parse_str(to_raw)?;
            let edge_type: EdgeType = label_raw.parse()?;
            let weight: f64 = weight_raw.parse()?;
            let probability = Probability::new(weight)?;

            edges.push((from_id, to_id, edge_type, probability));
        }
        Ok(edges)
    }

    /// Returns ALL propagation edges (SUPPORTS/DEFEATS/CAUSES) pointing INTO any
    /// belief in `ids`, each paired with its SOURCE's stored mean. The source is
    /// UNRESTRICTED (may lie outside `ids`).
    ///
    /// This is the complete incoming-edge set each node's posterior is re-derived
    /// from (spec Mimir.Beta: posteriorOf over the whole incoming list);
    /// `get_edges_among` only sees edges whose source is also in the set, which
    /// silently drops out-of-subgraph evidence. Returning the source mean inline
    /// (the MATCH already visits node `a`) lets the caller build `external_means`
    /// with NO per-source follow-up query. CONTRADICTS is excluded (propagation
    /// skips it). `UNION ALL` (not `UNION`) preserves duplicate parallel edges —
    /// two identical A→B edges are two evidence quanta, not one. AGE 1.x has no
    /// `[:A|B|C]` syntax, so three MATCH arms are combined.
    ///
    /// Each tuple: (from_id, to_id, edge_type, weight, source_mean).
    pub async fn get_incoming_edges(
        &self,
        ids: &[Uuid],
    ) -> Result<Vec<(Uuid, Uuid, EdgeType, Probability, f64)>> {
        let client = self.client.lock().await;
        self.get_incoming_edges_on(&client, ids).await
    }

    async fn get_incoming_edges_on(
        &self,
        client: &Client,
        ids: &[Uuid],
    ) -> Result<Vec<(Uuid, Uuid, EdgeType, Probability, f64)>> {
        if ids.is_empty() {
            return Ok(vec![]);
        }

        let g = &self.graph_name;
        let id_list = ids
            .iter()
            .map(|id| format!("'{}'", id))
            .collect::<Vec<_>>()
            .join(", ");

        // Source mean = a.alpha/(a.alpha+a.beta); computed in Cypher so the
        // caller needs no second fetch. (a.alpha/a.beta are always present
        // post-migration 005; an absent value casts to NULL and parse falls back
        // to 0.5, matching beta_mean's empty-Beta convention.)
        let arm = |label: &str| {
            format!(
                "  MATCH (a:Belief)-[r:{label}]->(b:Belief)\n  \
                 WHERE b.id IN [{id_list}]\n  \
                 RETURN a.id, b.id, type(r), r.weight, a.alpha, a.beta"
            )
        };
        let sql = format!(
            r#"SELECT from_id::text, to_id::text, label::text, weight::text, src_alpha::text, src_beta::text
FROM ag_catalog.cypher('{g}', $$
{sup}
  UNION ALL
{def}
  UNION ALL
{cau}
$$) AS (from_id ag_catalog.agtype, to_id ag_catalog.agtype, label ag_catalog.agtype, weight ag_catalog.agtype, src_alpha ag_catalog.agtype, src_beta ag_catalog.agtype)"#,
            sup = arm("SUPPORTS"),
            def = arm("DEFEATS"),
            cau = arm("CAUSES"),
        );

        let rows = client.query(&sql, &[]).await?;
        let mut edges = Vec::with_capacity(rows.len());
        for row in &rows {
            let from_id = Uuid::parse_str(row.get::<_, &str>("from_id"))?;
            let to_id = Uuid::parse_str(row.get::<_, &str>("to_id"))?;
            let edge_type: EdgeType = row.get::<_, &str>("label").parse()?;
            let weight: f64 = row.get::<_, &str>("weight").parse()?;
            let probability = Probability::new(weight)?;
            // Source mean from its stored (α, β); fall back to 0.5 (empty-Beta).
            let src_alpha: f64 = row
                .get::<_, Option<&str>>("src_alpha")
                .and_then(|s| s.parse().ok())
                .unwrap_or(0.0);
            let src_beta: f64 = row
                .get::<_, Option<&str>>("src_beta")
                .and_then(|s| s.parse().ok())
                .unwrap_or(0.0);
            let source_mean = crate::graph::beta_mean(src_alpha, src_beta);

            edges.push((from_id, to_id, edge_type, probability, source_mean));
        }
        Ok(edges)
    }

    // -----------------------------------------------------------------------
    // Documents
    // -----------------------------------------------------------------------

    /// Insert a DocumentChunk vertex into AGE.
    /// If the chunk has a parent_id, also inserts a CONTAINS edge from parent→child.
    pub async fn insert_document_chunk(&self, chunk: &DocumentChunk) -> Result<DocumentChunk> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let mut chunk = chunk.clone();
        chunk.id = tx.query_one("SELECT gen_random_uuid()", &[]).await?.get(0);
        self.insert_document_chunk_on(tx.client(), &chunk).await?;
        tx.commit().await?;
        Ok(chunk)
    }

    async fn insert_document_chunk_on(&self, client: &Client, chunk: &DocumentChunk) -> Result<()> {
        let g = &self.graph_name;
        let id = chunk.id.to_string();

        // sectionPath is a JSON array of strings — valid agtype list.
        let section_path_json = {
            let inner: Vec<String> = chunk
                .section_path
                .iter()
                .map(|s| format!(r#""{}""#, json_esc(s)))
                .collect();
            format!("[{}]", inner.join(", "))
        };

        // parentId is a UUID ([0-9a-f-] only) — no JSON or SQL escaping needed.
        let parent_prop = match chunk.parent_id {
            Some(p) => format!(r#", "parentId": "{}""#, p),
            None => String::new(),
        };
        let project_prop = match &chunk.project {
            Some(p) => format!(r#", "project": "{}""#, json_esc(p)),
            None => String::new(),
        };

        let agtype_json = format!(
            r#"{{"id": "{id}", "documentPath": "{}", "sectionPath": {section_path_json}, "content": "{}"{parent_prop}{project_prop}}}"#,
            json_esc(&chunk.document_path),
            json_esc(&chunk.content),
        );

        let extra_props = format!(
            "{}{}",
            if chunk.parent_id.is_some() {
                ", parentId: $parentId"
            } else {
                ""
            },
            if chunk.project.is_some() {
                ", project: $project"
            } else {
                ""
            }
        );
        let stmt = format!("age_ins_chunk_{}", chunk.id.simple());
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT * FROM ag_catalog.cypher('{g}', $$ \
             CREATE (c:DocumentChunk {{id: $id, documentPath: $documentPath, \
             sectionPath: $sectionPath, content: $content{extra_props}}}) \
             RETURN c.id $$, $1) AS (id ag_catalog.agtype)"
        );

        age_execute(client, &stmt, &prepare, &agtype_json).await?;

        // Insert CONTAINS edge from parent → child when parent exists.
        if let Some(parent_id) = chunk.parent_id {
            let pid = parent_id.to_string();
            let edge_sql = format!(
                r#"SELECT * FROM ag_catalog.cypher('{g}', $$
  MATCH (p:DocumentChunk {{id: '{pid}'}}), (c:DocumentChunk {{id: '{id}'}})
  CREATE (p)-[:CONTAINS]->(c)
  RETURN 1
$$) AS (ok ag_catalog.agtype)"#
            );
            client.query(&edge_sql, &[]).await?;
        }
        Ok(())
    }

    /// Insert one row into public.chunk_embeddings.
    pub async fn insert_chunk_embedding(&self, chunk_id: Uuid, embedding: &[f32]) -> Result<()> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        self.insert_chunk_embedding_on(tx.client(), chunk_id, embedding)
            .await?;
        tx.commit().await?;
        Ok(())
    }

    async fn insert_chunk_embedding_on(
        &self,
        client: &Client,
        chunk_id: Uuid,
        embedding: &[f32],
    ) -> Result<()> {
        let vec = Vector::from(embedding.to_vec());
        client
            .execute(
                "INSERT INTO public.chunk_embeddings (chunk_id, embedding) \
                 VALUES ($1, $2) \
                 ON CONFLICT (chunk_id) DO UPDATE SET embedding = EXCLUDED.embedding",
                &[&chunk_id, &vec],
            )
            .await?;
        Ok(())
    }

    /// Return chunk IDs for a given document path (used by clear_document).
    pub async fn get_chunk_ids_for_document(&self, path: &str) -> Result<Vec<Uuid>> {
        let client = self.client.lock().await;
        self.get_chunk_ids_for_document_on(&client, path).await
    }

    async fn get_chunk_ids_for_document_on(
        &self,
        client: &Client,
        path: &str,
    ) -> Result<Vec<Uuid>> {
        let g = &self.graph_name;
        let agtype_json = format!(r#"{{"documentPath": "{}"}}"#, json_esc(path));
        let stmt = format!("age_chunk_ids_by_path_{}", Uuid::new_v4().simple());
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT id::text \
             FROM ag_catalog.cypher('{g}', $$ \
             MATCH (c:DocumentChunk) WHERE c.documentPath = $documentPath RETURN c.id \
             $$, $1) AS (id agtype)"
        );
        let exec = format!("EXECUTE {stmt}('{}')", sql_esc(&agtype_json));
        client.simple_query(&prepare).await?;
        let msgs = client.simple_query(&exec).await;
        let _ = client.simple_query(&format!("DEALLOCATE {stmt}")).await;
        msgs?
            .iter()
            .filter_map(|m| {
                if let tokio_postgres::SimpleQueryMessage::Row(row) = m {
                    row.get(0).and_then(|s| Uuid::parse_str(s).ok())
                } else {
                    None
                }
            })
            .map(Ok)
            .collect()
    }

    /// Return chunk IDs tagged with a project (used by delete_project extension).
    pub async fn get_chunk_ids_by_project(&self, project: &str) -> Result<Vec<Uuid>> {
        let client = self.client.lock().await;
        self.get_chunk_ids_by_project_on(&client, project).await
    }

    async fn get_chunk_ids_by_project_on(
        &self,
        client: &Client,
        project: &str,
    ) -> Result<Vec<Uuid>> {
        let g = &self.graph_name;
        let agtype_json = format!(r#"{{"project": "{}"}}"#, json_esc(project));
        let stmt = format!("age_chunk_ids_by_proj_{}", Uuid::new_v4().simple());
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT id::text \
             FROM ag_catalog.cypher('{g}', $$ \
             MATCH (c:DocumentChunk) WHERE c.project = $project RETURN c.id \
             $$, $1) AS (id agtype)"
        );
        let exec = format!("EXECUTE {stmt}('{}')", sql_esc(&agtype_json));
        client.simple_query(&prepare).await?;
        let msgs = client.simple_query(&exec).await;
        let _ = client.simple_query(&format!("DEALLOCATE {stmt}")).await;
        msgs?
            .iter()
            .filter_map(|m| {
                if let tokio_postgres::SimpleQueryMessage::Row(row) = m {
                    row.get(0).and_then(|s| Uuid::parse_str(s).ok())
                } else {
                    None
                }
            })
            .map(Ok)
            .collect()
    }

    /// DETACH DELETE DocumentChunk vertices by IDs. No-op if ids is empty.
    pub async fn delete_document_chunks(&self, ids: &[Uuid]) -> Result<()> {
        if ids.is_empty() {
            return Ok(());
        }
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        self.delete_document_chunks_in(&tx, ids).await?;
        tx.commit().await?;
        Ok(())
    }

    async fn delete_document_chunks_in(
        &self,
        tx: &tokio_postgres::Transaction<'_>,
        ids: &[Uuid],
    ) -> Result<()> {
        let affected = self
            .detach_document_chunks_on(tx.client(), ids, false)
            .await?;
        self.recompute_learning(tx, None, affected).await
    }

    async fn detach_document_chunks_on(
        &self,
        client: &Client,
        ids: &[Uuid],
        weighted_only: bool,
    ) -> Result<HashSet<Uuid>> {
        if ids.is_empty() {
            return Ok(HashSet::new());
        }
        let g = &self.graph_name;
        let id_list = ids
            .iter()
            .map(|id| format!("'{id}'"))
            .collect::<Vec<_>>()
            .join(", ");
        let sql = format!(
            r#"SELECT * FROM ag_catalog.cypher('{g}', $$
  MATCH (c:DocumentChunk) WHERE c.id IN [{id_list}]
  DETACH DELETE c
  RETURN 1
$$) AS (ok ag_catalog.agtype)"#
        );
        let weight_filter = if weighted_only {
            " AND r.weight > 0.0"
        } else {
            ""
        };
        let grounded = client.query(&format!("SELECT id::text FROM ag_catalog.cypher('{g}', $$ MATCH (c:DocumentChunk)-[r:GROUNDS]->(b:Belief) WHERE c.id IN [{id_list}]{weight_filter} RETURN DISTINCT b.id $$) AS (id ag_catalog.agtype)"), &[]).await?;
        let affected = grounded
            .iter()
            .map(|row| Uuid::parse_str(row.get::<_, &str>(0)))
            .collect::<std::result::Result<_, _>>()?;
        client.query(&sql, &[]).await?;
        Ok(affected)
    }

    /// Delete embedding rows for the given chunk IDs.
    pub async fn delete_chunk_embeddings(&self, ids: &[Uuid]) -> Result<()> {
        if ids.is_empty() {
            return Ok(());
        }
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        self.delete_chunk_embeddings_on(tx.client(), ids).await?;
        tx.commit().await?;
        Ok(())
    }

    async fn delete_chunk_embeddings_on(&self, client: &Client, ids: &[Uuid]) -> Result<()> {
        if ids.is_empty() {
            return Ok(());
        }
        client
            .execute(
                "DELETE FROM public.chunk_embeddings WHERE chunk_id = ANY($1)",
                &[&ids],
            )
            .await?;
        Ok(())
    }

    pub(crate) async fn query_document_hits(
        &self,
        query: &[f32],
        project: Option<&str>,
        limit: Option<usize>,
    ) -> Result<Vec<QueryResult>> {
        let mut client = self.client.lock().await;
        let tx = client
            .build_transaction()
            .read_only(true)
            .isolation_level(tokio_postgres::IsolationLevel::RepeatableRead)
            .start()
            .await?;
        let ids = match project {
            Some(project) => {
                self.get_chunk_ids_by_project_on(tx.client(), project)
                    .await?
            }
            None => {
                let graph = &self.graph_name;
                tx.query(
                    &format!("SELECT id::text FROM ag_catalog.cypher('{graph}', $$ MATCH (c:DocumentChunk) RETURN c.id $$) AS (id ag_catalog.agtype)"),
                    &[],
                )
                .await?
                .iter()
                .map(|row| Uuid::parse_str(row.get(0)))
                .collect::<std::result::Result<Vec<_>, _>>()?
            }
        };
        let query = Vector::from(query.to_vec());
        let limit_clause = limit
            .map(|count| format!("LIMIT {count}"))
            .unwrap_or_default();
        let sql = format!(
            "SELECT chunk_id FROM public.chunk_embeddings \
             WHERE chunk_id = ANY($2) AND vector_norm(embedding) > 0.0 \
             ORDER BY embedding <=> $1 {limit_clause}"
        );
        let rows = tx.query(&sql, &[&query, &ids]).await?;
        let mut hits = Vec::with_capacity(rows.len());
        for row in rows {
            let id: Uuid = row.get("chunk_id");
            let chunk = self
                .get_chunk_by_id_on(tx.client(), id)
                .await?
                .ok_or_else(|| {
                    anyhow::anyhow!(
                        "Indexed passage {id} could not be read in the search snapshot."
                    )
                })?;
            let parent_content = match chunk.parent_id {
                Some(parent_id) => self
                    .get_chunk_by_id_on(tx.client(), parent_id)
                    .await?
                    .filter(|parent| {
                        parent.project == chunk.project
                            && parent.document_path == chunk.document_path
                    })
                    .map(|parent| parent.content),
                None => None,
            };
            hits.push(QueryResult {
                id: chunk.id.to_string(),
                document_path: chunk.document_path,
                section_path: chunk.section_path,
                content: chunk.content,
                parent_content,
            });
        }
        tx.commit().await?;
        Ok(hits)
    }

    // -----------------------------------------------------------------------
    // Belief embeddings (vector half of hybrid query_relevant)
    // -----------------------------------------------------------------------

    pub(crate) fn configure_encoder(&mut self, cfg: &crate::config::EmbeddingsConfig) {
        use crate::config::EmbeddingBackend;
        self.encoder = match cfg.backend {
            EmbeddingBackend::Local => {
                self.dimension = Some(crate::embed::LOCAL_DIM as i32);
                "BAAI/bge-base-en-v1.5/windows-mean-v1".to_owned()
            }
            EmbeddingBackend::Voyage => format!("voyage/{}", cfg.model),
            EmbeddingBackend::OpenAi => format!("openai/{}", cfg.model),
        };
    }

    // Both ranking and repair use this predicate. NULL receipts belong to
    // the pre-receipt schema and must never be inferred from current settings.
    const CURRENT: &'static str = "b.encoder_revision=$3 AND vector_norm(b.embedding)>0
        AND ($4::int IS NULL OR vector_dims(b.embedding)=$4)
        AND b.input_digest=encode(sha256(convert_to(c.content,'UTF8')),'hex')
        AND b.output_digest=encode(sha256(vector_send(b.embedding)),'hex')";

    pub(crate) async fn current_receipt(&self, id: Uuid, text: &str) -> Result<bool> {
        let client = self.client.lock().await;
        self.has_receipt(&client, id, text).await
    }

    async fn has_receipt(&self, client: &Client, id: Uuid, text: &str) -> Result<bool> {
        let sql = format!(
            "SELECT EXISTS (SELECT 1 FROM public.belief_embeddings b,
            (SELECT $2::text content) c WHERE b.belief_id=$1 AND {})",
            Self::CURRENT
        );
        Ok(client
            .query_one(&sql, &[&id, &text, &self.encoder, &self.dimension])
            .await?
            .get(0))
    }

    pub(crate) fn accepts_vector(&self, vector: &[f32]) -> bool {
        crate::usable_cosine_vector(vector)
            && self
                .dimension
                .is_none_or(|size| size as usize == vector.len())
    }

    async fn write_vector(
        &self,
        client: &Client,
        id: Uuid,
        text: &str,
        vector: &[f32],
    ) -> Result<()> {
        ensure!(
            self.accepts_vector(vector),
            "Invalid vector for configured encoder."
        );
        client.execute("INSERT INTO public.belief_embeddings
            (belief_id,embedding,encoder_revision,input_digest,output_digest)
            VALUES ($1,$2,$3,encode(sha256(convert_to($4,'UTF8')),'hex'),encode(sha256(vector_send($2)),'hex'))
            ON CONFLICT (belief_id) DO UPDATE SET embedding=EXCLUDED.embedding,
                encoder_revision=EXCLUDED.encoder_revision,input_digest=EXCLUDED.input_digest,
                output_digest=EXCLUDED.output_digest",
            &[&id, &Vector::from(vector.to_vec()), &self.encoder, &text]).await?;
        Ok(())
    }

    // Only outstanding inputs cross the database boundary. Order by the
    // durable vertex sequence, independently of the planner's scan order.
    async fn outstanding_on(
        &self,
        tx: &tokio_postgres::Transaction<'_>,
        selected: Option<&[Uuid]>,
    ) -> Result<(usize, Vec<(Uuid, String)>)> {
        let excluded: Vec<_> = Self::superseded_in(tx).await?.into_iter().collect();
        let sql = format!(
            "SELECT c.id, CASE WHEN {} THEN NULL ELSE c.content END
             FROM (SELECT identity::uuid AS id, content, seq::bigint AS seq
               FROM ag_catalog.cypher('{}', $$
               MATCH (n:Belief) RETURN n.id,n.content,n.memory_type,id(n)
               $$) AS (identity text,content text,kind text,seq text)
               WHERE kind IS DISTINCT FROM 'working' AND NOT (identity::uuid=ANY($1))
                 AND ($2::uuid[] IS NULL OR identity::uuid=ANY($2))) c
             LEFT JOIN public.belief_embeddings b ON b.belief_id=c.id ORDER BY c.seq",
            Self::CURRENT,
            self.graph_name
        );
        let rows = tx
            .query(
                &sql,
                &[&excluded, &selected, &self.encoder, &self.dimension],
            )
            .await?;
        let mut seen = HashSet::new();
        let mut pending = Vec::new();
        for row in rows {
            let id: Uuid = row.try_get(0)?;
            ensure!(seen.insert(id), "Duplicate belief identity.");
            if let Some(text) = row.try_get::<_, Option<String>>(1)? {
                pending.push((id, text));
            }
        }
        Ok((seen.len(), pending))
    }

    async fn inventory_on(
        &self,
        tx: &tokio_postgres::Transaction<'_>,
    ) -> Result<(usize, std::collections::BTreeMap<Uuid, String>)> {
        let (total, pending) = self.outstanding_on(tx, None).await?;
        Ok((total, pending.into_iter().collect()))
    }

    pub(crate) async fn repair_queue(&self) -> Result<Vec<(Uuid, String)>> {
        let mut client = self.client.lock().await;
        let tx = client
            .build_transaction()
            .isolation_level(tokio_postgres::IsolationLevel::RepeatableRead)
            .read_only(true)
            .start()
            .await?;
        let (_, jobs) = self.outstanding_on(&tx, None).await?;
        tx.commit().await?;
        Ok(jobs)
    }

    pub(crate) async fn publish_repairs(
        &self,
        jobs: &[(Uuid, String)],
        vectors: &[Vec<f32>],
    ) -> Result<usize> {
        ensure!(jobs.len() == vectors.len(), "Wrong repair response length.");
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let ids: Vec<_> = jobs.iter().map(|j| j.0).collect();
        let mut pending: std::collections::HashMap<_, _> = self
            .outstanding_on(&tx, Some(&ids))
            .await?
            .1
            .into_iter()
            .collect();
        let mut count = 0;
        for ((id, text), vector) in jobs.iter().zip(vectors) {
            if pending.remove(id).as_ref() == Some(text) {
                self.write_vector(tx.client(), *id, text, vector).await?;
                ensure!(
                    self.has_receipt(tx.client(), *id, text).await?,
                    "Repair verification failed."
                );
                count += 1;
            }
        }
        tx.commit().await?;
        Ok(count)
    }

    pub(crate) async fn missing_vectors(&self) -> Result<std::collections::BTreeMap<Uuid, String>> {
        Ok(self.inventory().await?.1)
    }

    pub(crate) async fn inventory(
        &self,
    ) -> Result<(usize, std::collections::BTreeMap<Uuid, String>)> {
        let mut client = self.client.lock().await;
        let tx = client
            .build_transaction()
            .isolation_level(tokio_postgres::IsolationLevel::RepeatableRead)
            .read_only(true)
            .start()
            .await?;
        let missing = self.inventory_on(&tx).await?;
        tx.commit().await?;
        Ok(missing)
    }

    pub(crate) async fn publish_missing_vectors(
        &self,
        prepared: &[(Uuid, String, Vec<f32>)],
    ) -> Result<usize> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let mut missing = self.inventory_on(&tx).await?.1;
        for (id, text, vector) in prepared {
            ensure!(
                crate::usable_cosine_vector(vector) && vector.len() == prepared[0].2.len(),
                "Invalid or inconsistent backfill vectors."
            );
            ensure!(
                missing.remove(id).as_ref() == Some(text),
                "Backfill selection changed. Retry from the beginning."
            );
        }
        ensure!(
            missing.is_empty(),
            "Backfill selection grew. Retry from the beginning."
        );
        for (id, text, vector) in prepared {
            self.write_vector(tx.client(), *id, text, vector).await?;
        }
        ensure!(
            self.inventory_on(&tx).await?.1.is_empty(),
            "Receipt verification failed. Rolling back the backfill."
        );
        tx.commit().await.map_err(|error| {
            if error.as_db_error().is_some() {
                anyhow::Error::new(error).context("PostgreSQL rejected the backfill commit.")
            } else {
                anyhow::Error::new(error).context("The backfill commit outcome is unknown. Run mimir reembed again to check the current missing vectors.")
            }
        })?;
        Ok(prepared.len())
    }

    pub(crate) async fn publish_current_vector(
        &self,
        source: &Belief,
        vector: &[f32],
    ) -> Result<()> {
        ensure!(
            crate::usable_cosine_vector(vector),
            "Invalid belief vector."
        );
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let Some(current) = self.get_belief_on(tx.client(), source.id).await? else {
            return Ok(());
        };
        ensure!(
            current.content == source.content,
            "Belief changed before embedding publication."
        );
        self.write_vector(tx.client(), source.id, &source.content, vector)
            .await?;
        tx.commit().await?;
        Ok(())
    }

    /// Insert or replace the embedding for a belief.
    pub async fn insert_belief_embedding(&self, belief_id: Uuid, embedding: &[f32]) -> Result<()> {
        let source = self
            .get_belief(belief_id)
            .await?
            .context("Unknown belief")?;
        self.publish_current_vector(&source, embedding).await
    }

    /// Delete embedding rows for the given belief IDs. No-op if `ids` is empty.
    pub async fn delete_belief_embeddings(&self, ids: &[Uuid]) -> Result<()> {
        if ids.is_empty() {
            return Ok(());
        }
        let client = self.client.lock().await;
        client
            .execute(
                "DELETE FROM public.belief_embeddings WHERE belief_id = ANY($1)",
                &[&ids],
            )
            .await?;
        Ok(())
    }

    /// Cosine nearest-neighbour search over belief_embeddings.
    /// Returns belief IDs ordered by ascending cosine distance (most similar first).
    /// limit=0 means no limit.
    pub async fn query_beliefs_by_vector(
        &self,
        query_vec: &[f32],
        limit: usize,
    ) -> Result<Vec<Uuid>> {
        let vec = Vector::from(query_vec.to_vec());
        let limit_clause = if limit > 0 {
            format!("LIMIT {limit}")
        } else {
            String::new()
        };
        let sql = format!(
            "SELECT belief_id::text FROM public.belief_embeddings \
             ORDER BY embedding <=> $1 {limit_clause}"
        );
        let client = self.client.lock().await;
        let rows = client.query(&sql, &[&vec]).await?;
        rows.iter()
            .map(|r| Ok(Uuid::parse_str(r.get::<_, &str>("belief_id"))?))
            .collect()
    }

    /// Rank every eligible belief whose stored vector has a cosine direction.
    pub(crate) async fn rank_eligible_belief_vectors_on(
        &self,
        client: &Client,
        query_vec: &[f32],
        beliefs: &[Belief],
    ) -> Result<Vec<Uuid>> {
        let ids: Vec<_> = beliefs.iter().map(|b| b.id).collect();
        let texts: Vec<_> = beliefs.iter().map(|b| b.content.as_str()).collect();
        let vec = Vector::from(query_vec.to_vec());
        let sql = format!(
            "SELECT b.belief_id FROM unnest($1::uuid[], $2::text[]) c(id,content)
             JOIN public.belief_embeddings b ON b.belief_id=c.id WHERE {}
             ORDER BY b.embedding <=> $5, b.belief_id",
            Self::CURRENT
        );
        let rows = client
            .query(
                &sql,
                &[&ids, &texts, &self.encoder, &(query_vec.len() as i32), &vec],
            )
            .await?;
        Ok(rows.iter().map(|row| row.get(0)).collect())
    }

    /// Cosine nearest-neighbour search over chunk_embeddings, returning (chunk_id, similarity).
    /// similarity = 1.0 - cosine_distance. Results ordered by similarity descending.
    /// limit=0 means no limit. Used by auto-grounding in insert_belief.
    pub async fn query_chunks_by_vector_scored(
        &self,
        query_vec: &[f32],
        limit: usize,
        filter_ids: Option<&[Uuid]>,
    ) -> Result<Vec<(Uuid, f64)>> {
        let vec = Vector::from(query_vec.to_vec());
        let limit_clause = if limit > 0 {
            format!("LIMIT {limit}")
        } else {
            String::new()
        };
        let client = self.client.lock().await;
        let rows = match filter_ids {
            None => {
                let sql = format!(
                    "SELECT chunk_id::text, 1.0 - (embedding <=> $1) AS similarity \
                     FROM public.chunk_embeddings \
                     ORDER BY embedding <=> $1 {limit_clause}"
                );
                client.query(&sql, &[&vec]).await?
            }
            Some(ids) => {
                let sql = format!(
                    "SELECT chunk_id::text, 1.0 - (embedding <=> $1) AS similarity \
                     FROM public.chunk_embeddings \
                     WHERE chunk_id = ANY($2) \
                     ORDER BY embedding <=> $1 {limit_clause}"
                );
                client.query(&sql, &[&vec, &ids]).await?
            }
        };
        rows.iter()
            .map(|r| {
                let id = Uuid::parse_str(r.get::<_, &str>("chunk_id"))?;
                let sim: f64 = r.get("similarity");
                Ok((id, sim))
            })
            .collect()
    }

    /// Cosine nearest-neighbour search over belief_embeddings, returning (belief_id, similarity).
    /// similarity = 1.0 - cosine_distance. Results ordered by similarity descending.
    /// limit=0 means no limit. Used by auto-grounding in load_document.
    pub async fn query_beliefs_by_vector_scored(
        &self,
        query_vec: &[f32],
        limit: usize,
    ) -> Result<Vec<(Uuid, f64)>> {
        let vec = Vector::from(query_vec.to_vec());
        let limit_clause = if limit > 0 {
            format!("LIMIT {limit}")
        } else {
            String::new()
        };
        let sql = format!(
            "SELECT belief_id::text, 1.0 - (embedding <=> $1) AS similarity \
             FROM public.belief_embeddings \
             ORDER BY embedding <=> $1 {limit_clause}"
        );
        let client = self.client.lock().await;
        let rows = client.query(&sql, &[&vec]).await?;
        rows.iter()
            .map(|r| {
                let id = Uuid::parse_str(r.get::<_, &str>("belief_id"))?;
                let sim: f64 = r.get("similarity");
                Ok((id, sim))
            })
            .collect()
    }

    /// Belief IDs that already have an embedding row (used by `reembed` to skip).
    pub async fn list_embedded_belief_ids(&self) -> Result<Vec<Uuid>> {
        let client = self.client.lock().await;
        let rows = client
            .query("SELECT belief_id::text FROM public.belief_embeddings", &[])
            .await?;
        rows.iter()
            .map(|r| Ok(Uuid::parse_str(r.get::<_, &str>("belief_id"))?))
            .collect()
    }

    /// Fetch a single DocumentChunk by ID.
    pub async fn get_chunk_by_id(&self, id: Uuid) -> Result<Option<DocumentChunk>> {
        let client = self.client.lock().await;
        self.get_chunk_by_id_on(&client, id).await
    }

    async fn get_chunk_by_id_on(&self, client: &Client, id: Uuid) -> Result<Option<DocumentChunk>> {
        let g = &self.graph_name;
        let id_str = id.to_string();
        let sql = format!(
            r#"SELECT
  id::text,
  document_path,
  section_path,
  content::text,
  parent_id,
  project::text
FROM ag_catalog.cypher('{g}', $$
  MATCH (c:DocumentChunk {{id: '{id_str}'}})
  RETURN c.id, c.documentPath, c.sectionPath, c.content, c.parentId, c.project
$$) {CHUNK_RETURN_COLUMNS}"#
        );
        let rows = client.query(&sql, &[]).await?;
        if rows.is_empty() {
            return Ok(None);
        }
        Ok(Some(chunk_from_row(&rows[0])?))
    }

    // -----------------------------------------------------------------------
    // Evidence edges (GROUNDS): DocumentChunk → Belief
    //
    // GROUNDS adds local evidence to a belief. Dependency traversal follows
    // belief-to-belief links, then recalculates their targets from all evidence.
    // -----------------------------------------------------------------------

    /// Record evidence and atomically recalculate the target and its dependents
    /// for a positive weight. A zero-weight link records the source only.
    pub async fn insert_evidence(
        &self,
        chunk_id: Uuid,
        belief_id: Uuid,
        weight: Probability,
    ) -> Result<()> {
        let g = &self.graph_name;
        let c = chunk_id.to_string();
        let b = belief_id.to_string();
        let w = weight.value();

        let create_sql = format!(
            r#"SELECT * FROM ag_catalog.cypher('{g}', $$
  MATCH (c:DocumentChunk {{id: '{c}'}}), (b:Belief {{id: '{b}'}})
  CREATE (c)-[r:GROUNDS {{weight: {w}}}]->(b)
  RETURN r.weight
$$) AS (weight ag_catalog.agtype)"#
        );
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;

        // Step 1: create the GROUNDS edge (errors if endpoints missing).
        let rows = tx.query(&create_sql, &[]).await?;
        if rows.is_empty() {
            bail!(
                "insert_evidence: chunk or belief not found (chunk={}, belief={})",
                c,
                b
            );
        }

        if w > 0.0 {
            self.recompute_learning(&tx, None, [belief_id].into())
                .await?;
        }

        tx.commit().await?;
        Ok(())
    }

    /// Total grounding mass per belief over all beliefs: Σ k·wᵢ per belief_id.
    /// Used by decay to resist pull toward prior in proportion to evidence mass
    /// (spec Mimir.Beta CCoupling.coupling-increases-strength).
    /// Returns only beliefs that have at least one GROUNDS edge.
    pub async fn get_grounding_mass_all(&self) -> Result<HashMap<Uuid, f64>> {
        let client = self.client.lock().await;
        self.get_grounding_mass_all_on(&client).await
    }

    async fn get_grounding_mass_all_on(&self, client: &Client) -> Result<HashMap<Uuid, f64>> {
        let g = &self.graph_name;
        let sql = format!(
            r#"SELECT belief_id::text, total_weight::text
FROM ag_catalog.cypher('{g}', $$
  MATCH (c:DocumentChunk)-[r:GROUNDS]->(b:Belief)
  RETURN b.id, sum(r.weight)
$$) AS (belief_id ag_catalog.agtype, total_weight ag_catalog.agtype)"#
        );
        let rows = client.query(&sql, &[]).await?;
        let mut out = HashMap::with_capacity(rows.len());
        for row in &rows {
            let id = Uuid::parse_str(row.get::<_, &str>("belief_id"))?;
            let total: f64 = row.get::<_, &str>("total_weight").parse()?;
            out.insert(id, total * EVIDENCE_MASS_K);
        }
        Ok(out)
    }

    /// For a set of beliefs, return their grounding as (belief_id, chunk_id, weight).
    pub async fn get_evidence_for_beliefs(
        &self,
        belief_ids: &[Uuid],
    ) -> Result<Vec<(Uuid, Uuid, f64)>> {
        if belief_ids.is_empty() {
            return Ok(vec![]);
        }
        let g = &self.graph_name;
        let id_list = belief_ids
            .iter()
            .map(|i| format!("'{}'", i))
            .collect::<Vec<_>>()
            .join(", ");
        let sql = format!(
            r#"SELECT belief_id::text, chunk_id::text, weight::text
FROM ag_catalog.cypher('{g}', $$
  MATCH (c:DocumentChunk)-[r:GROUNDS]->(b:Belief)
  WHERE b.id IN [{id_list}]
  RETURN b.id, c.id, r.weight
$$) AS (belief_id ag_catalog.agtype, chunk_id ag_catalog.agtype, weight ag_catalog.agtype)"#
        );
        let client = self.client.lock().await;
        let rows = client.query(&sql, &[]).await?;
        let mut out = Vec::with_capacity(rows.len());
        for row in &rows {
            let belief_id = Uuid::parse_str(row.get::<_, &str>("belief_id"))?;
            let chunk_id = Uuid::parse_str(row.get::<_, &str>("chunk_id"))?;
            let weight: f64 = row.get::<_, &str>("weight").parse()?;
            out.push((belief_id, chunk_id, weight));
        }
        Ok(out)
    }

    /// Read each grounding link together with its passage in one database view.
    pub(crate) async fn read_evidence(
        &self,
        belief_ids: &[Uuid],
        limit: Option<usize>,
    ) -> Result<HashMap<Uuid, Vec<crate::EvidenceRef>>> {
        let client = self.client.lock().await;
        self.read_evidence_on(&client, belief_ids, limit).await
    }

    pub(crate) async fn read_evidence_on(
        &self,
        client: &Client,
        belief_ids: &[Uuid],
        limit: Option<usize>,
    ) -> Result<HashMap<Uuid, Vec<crate::EvidenceRef>>> {
        let mut by_belief = HashMap::<_, Vec<_>>::new();
        if belief_ids.is_empty() {
            return Ok(by_belief);
        }
        let g = &self.graph_name;
        let ids = belief_ids
            .iter()
            .map(|id| format!("'{id}'"))
            .collect::<Vec<_>>()
            .join(", ");
        let sql = format!(
            r#"SELECT belief_id, chunk_id, document_path, section_path, content, weight
FROM ag_catalog.cypher('{g}', $$
  MATCH (c:DocumentChunk)-[r:GROUNDS]->(b:Belief)
  WHERE b.id IN [{ids}]
  RETURN b.id, c.id, c.documentPath, c.sectionPath, c.content, r.weight
$$) AS (
  belief_id text, chunk_id text, document_path text,
  section_path text, content text, weight text
)"#
        );
        let rows = client.query(&sql, &[]).await?;
        for row in rows {
            let belief_id = Uuid::parse_str(row.get("belief_id"))?;
            let content: &str = row.get("content");
            by_belief
                .entry(belief_id)
                .or_default()
                .push(crate::EvidenceRef {
                    chunk_id: Uuid::parse_str(row.get("chunk_id"))?,
                    document_path: row.get("document_path"),
                    section_path: serde_json::from_str(row.get("section_path")).unwrap_or_default(),
                    snippet: content.trim().to_owned(),
                    weight: row.get::<_, &str>("weight").parse()?,
                });
        }
        for references in by_belief.values_mut() {
            references.sort_by(|a, b| {
                b.weight
                    .partial_cmp(&a.weight)
                    .unwrap_or(std::cmp::Ordering::Equal)
            });
            if let Some(limit) = limit {
                references.truncate(limit);
            }
        }
        Ok(by_belief)
    }

    /// Remove every GROUNDS edge for the pair, recalculating in the same
    /// transaction if the removal changes the evidence weight.
    pub async fn delete_evidence(&self, chunk_id: Uuid, belief_id: Uuid) -> Result<()> {
        let g = &self.graph_name;
        let c = chunk_id.to_string();
        let b = belief_id.to_string();
        let sql = format!(
            r#"SELECT weight::text FROM ag_catalog.cypher('{g}', $$
  MATCH (c:DocumentChunk {{id: '{c}'}})-[r:GROUNDS]->(b:Belief {{id: '{b}'}})
  WITH r, r.weight AS weight
  DELETE r
  RETURN weight
$$) AS (weight ag_catalog.agtype)"#
        );
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let mut removed_positive_weight = false;
        for row in tx.query(&sql, &[]).await? {
            let weight = row.get::<_, &str>(0).parse::<f64>()?;
            removed_positive_weight |= weight > 0.0;
        }
        if removed_positive_weight {
            self.recompute_learning(&tx, None, [belief_id].into())
                .await?;
        }
        tx.commit().await?;
        Ok(())
    }

    /// One observation of the propagation graph for unscoped retrieval.
    /// Keep both endpoints even when a node cannot itself appear in results.
    #[cfg(test)]
    pub(crate) async fn retrieval_links(&self) -> Result<HashMap<Uuid, Vec<Uuid>>> {
        let client = self.client.lock().await;
        self.retrieval_links_on(&client).await
    }

    pub(crate) async fn retrieval_links_on(
        &self,
        client: &Client,
    ) -> Result<HashMap<Uuid, Vec<Uuid>>> {
        let arms = ["SUPPORTS", "CAUSES", "DEFEATS"]
            .iter()
            .map(|label| format!("MATCH (s:Belief)-[:{label}]->(n:Belief) RETURN s.id, n.id"))
            .collect::<Vec<_>>()
            .join(" UNION ");
        let sql = format!(
            "SELECT source, target FROM ag_catalog.cypher('{}', $$ {arms} $$) AS (source text, target text)",
            self.graph_name
        );
        let rows = client.query(&sql, &[]).await?;
        let mut links = HashMap::<Uuid, Vec<Uuid>>::new();
        for row in rows {
            let source = Uuid::parse_str(row.try_get(0)?)?;
            let target = Uuid::parse_str(row.try_get(1)?)?;
            links.entry(source).or_default().push(target);
        }
        Ok(links)
    }

    /// Returns all Belief nodes reachable from `start_id` via PROPAGATION edges
    /// (SUPPORTS, CAUSES, or DEFEATS) — the propagation recompute set.
    ///
    /// Spec Mimir.Graph (propagation scope): the set is the UNBOUNDED transitive
    /// closure under SUPPORTS ∪ CAUSES ∪ DEFEATS (`Reaches` / `reaches-closed`),
    /// so a bare S→DEFEATS→T reaches T (`defeat-target-is-reached`) and no
    /// affected descendant is excluded by a depth cap. CONTRADICTS is excluded
    /// (it is detected, never propagated).
    ///
    /// A frontier of direct edges permits mixed relation paths. Expanded
    /// identities are visited once, with no depth limit and no duplicate rows.
    pub async fn get_downstream_beliefs(&self, start_id: Uuid) -> Result<Vec<Belief>> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let result = self.downstream_on(tx.client(), start_id, false).await?;
        tx.commit().await?;
        Ok(result)
    }

    /// Direct (1-hop) SUPPORTS/CAUSES/DEFEATS successors of `start_id`, scoped
    /// to `project` (matches `project = $project OR project IS NULL`, same
    /// semantics as `list_beliefs_by_project`).
    ///
    /// This exists so a project-scoped caller can walk the transitive closure
    /// hop-by-hop in application code, stopping the frontier at any node
    /// outside scope — a scoped node reached only via an out-of-scope
    /// intermediate is correctly excluded, unlike filtering
    /// `get_downstream_beliefs`'s unbounded closure by endpoint alone (which
    /// admits a node whose only path back into scope bridges through an
    /// out-of-scope node). AGE 1.x cannot express this as one query: it has no
    /// `[:A|B|C]` relationship-type OR syntax (three MATCH clauses UNION'd,
    /// same as `get_downstream_beliefs`) and, verified directly against the
    /// live server, no `all(x IN list WHERE ...)` list-predicate support
    /// either (`ERROR: syntax error at or near "("`), so per-hop-node
    /// filtering cannot be inlined into a single variable-length-path query.
    pub async fn get_direct_downstream_by_project(
        &self,
        start_id: Uuid,
        project: &str,
    ) -> Result<Vec<Belief>> {
        let client = self.client.lock().await;
        self.get_direct_downstream_by_project_on(&client, start_id, project)
            .await
    }

    pub(crate) async fn get_direct_downstream_by_project_on(
        &self,
        client: &Client,
        start_id: Uuid,
        project: &str,
    ) -> Result<Vec<Belief>> {
        let g = &self.graph_name;
        let id_str = start_id.to_string();
        let agtype_json = format!(r#"{{"project": "{}"}}"#, json_esc(project));
        let stmt = format!("age_direct_downstream_proj_{}", Uuid::new_v4().simple());
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT \
             id::text, content::text, probability::text, confidence::text, \
             alpha::text, beta::text, alpha0::text, beta0::text, \
             created_at::text, last_activated_at::text, memory_type::text, project::text \
             FROM ag_catalog.cypher('{g}', $$ \
             MATCH (s:Belief {{id: '{id_str}'}})-[:SUPPORTS]->(n:Belief) \
             WHERE n.project = $project OR n.project IS NULL \
             RETURN n.id, n.content, n.probability, n.confidence, n.alpha, n.beta, n.alpha0, n.beta0, n.created_at, n.last_activated_at, n.memory_type, n.project \
             UNION \
             MATCH (s:Belief {{id: '{id_str}'}})-[:CAUSES]->(n:Belief) \
             WHERE n.project = $project OR n.project IS NULL \
             RETURN n.id, n.content, n.probability, n.confidence, n.alpha, n.beta, n.alpha0, n.beta0, n.created_at, n.last_activated_at, n.memory_type, n.project \
             UNION \
             MATCH (s:Belief {{id: '{id_str}'}})-[:DEFEATS]->(n:Belief) \
             WHERE n.project = $project OR n.project IS NULL \
             RETURN n.id, n.content, n.probability, n.confidence, n.alpha, n.beta, n.alpha0, n.beta0, n.created_at, n.last_activated_at, n.memory_type, n.project \
             $$, $1) {BELIEF_RETURN_COLUMNS}"
        );

        let rows = age_query_rows(client, &stmt, &prepare, &agtype_json).await?;
        let mut beliefs = Vec::with_capacity(rows.len());
        for row in &rows {
            beliefs.push(belief_from_simple_row(row)?);
        }
        Ok(beliefs)
    }

    /// Read the scoped direct neighbors of a group of source identities in
    /// one database observation. Empty sources remain present in the result.
    pub async fn get_direct_downstream_batch_by_project(
        &self,
        sources: &[Uuid],
        project: &str,
    ) -> Result<HashMap<Uuid, Vec<Belief>>> {
        let client = self.client.lock().await;
        self.get_direct_downstream_batch_by_project_on(&client, sources, project)
            .await
    }

    pub(crate) async fn get_direct_downstream_batch_by_project_on(
        &self,
        client: &Client,
        sources: &[Uuid],
        project: &str,
    ) -> Result<HashMap<Uuid, Vec<Belief>>> {
        let mut result: HashMap<Uuid, Vec<Belief>> =
            sources.iter().map(|id| (*id, Vec::new())).collect();
        if sources.is_empty() {
            return Ok(result);
        }
        let ids = sources
            .iter()
            .map(|id| format!("'{id}'"))
            .collect::<Vec<_>>()
            .join(",");
        let g = &self.graph_name;
        let params = format!(r#"{{"project": "{}"}}"#, json_esc(project));
        let stmt = format!("age_direct_batch_{}", Uuid::new_v4().simple());
        let fields = "n.id, n.content, n.probability, n.confidence, n.alpha, n.beta, n.alpha0, n.beta0, n.created_at, n.last_activated_at, n.memory_type, n.project, s.id";
        let clauses = ["SUPPORTS", "CAUSES", "DEFEATS"].iter().map(|kind| format!(
            "MATCH (s:Belief)-[:{kind}]->(n:Belief) WHERE s.id IN [{ids}] AND (n.project = $project OR n.project IS NULL) RETURN {fields}"
        )).collect::<Vec<_>>().join(" UNION ");
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT id::text, content::text, probability::text, confidence::text, alpha::text, beta::text, alpha0::text, beta0::text, created_at::text, last_activated_at::text, memory_type::text, project::text, source::text FROM ag_catalog.cypher('{g}', $$ {clauses} $$, $1) AS (id text, content text, probability text, confidence text, alpha text, beta text, alpha0 text, beta0 text, created_at text, last_activated_at text, memory_type text, project text, source text)"
        );
        for row in age_query_rows(client, &stmt, &prepare, &params).await? {
            let source = Uuid::parse_str(
                row.get("source")
                    .ok_or_else(|| anyhow::anyhow!("missing source"))?,
            )?;
            result
                .get_mut(&source)
                .ok_or_else(|| anyhow::anyhow!("unexpected batch source"))?
                .push(belief_from_simple_row(&row)?);
        }
        Ok(result)
    }

    /// Complete distinct causal descendants, using the same unbounded
    /// frontier as propagation but admitting only CAUSES edges.
    pub async fn get_causal_downstream_beliefs(&self, start_id: Uuid) -> Result<Vec<Belief>> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let result = self.downstream_on(tx.client(), start_id, true).await?;
        tx.commit().await?;
        Ok(result)
    }
}

impl AgeStore {
    /// Page in PostgreSQL, before rows cross the connection. Unlike the legacy
    /// full-list path, this never decodes all belief contents to return one page.
    pub async fn list_beliefs_page(
        &self,
        project: Option<&str>,
        memory_type: Option<MemoryType>,
        limit: usize,
        offset: usize,
    ) -> Result<(Vec<Belief>, usize)> {
        anyhow::ensure!(
            limit > 0,
            "limit must be positive when supplied; omit it for all beliefs"
        );
        anyhow::ensure!(offset <= i64::MAX as usize, "offset is too large");
        let mut filters = Vec::new();
        if project.is_some() {
            filters.push("(n.project = $project OR n.project IS NULL)".to_owned());
        }
        if let Some(mt) = memory_type {
            filters.push(match mt {
                MemoryType::Fact => "(n.memory_type IS NULL OR (n.memory_type <> 'experiential' AND n.memory_type <> 'working'))".to_owned(),
                _ => format!("n.memory_type = '{}'",mt.as_str()),
            });
        }
        let filter = if filters.is_empty() {
            String::new()
        } else {
            format!("WHERE {}", filters.join(" AND "))
        };
        let params = serde_json::json!({"project":project}).to_string();
        let g = &self.graph_name;
        let client = self.client.lock().await;
        let count_stmt = format!("age_page_count_{}", Uuid::new_v4().simple());
        let count_sql = format!("PREPARE {count_stmt}(agtype) AS SELECT total::text FROM ag_catalog.cypher('{g}', $$ MATCH (n:Belief) {filter} RETURN count(n) $$, $1) AS (total ag_catalog.agtype)");
        let counts = age_query_rows(&client, &count_stmt, &count_sql, &params).await?;
        let total = counts[0]
            .get("total")
            .ok_or_else(|| anyhow::anyhow!("missing count"))?
            .parse()?;
        let stmt = format!("age_page_{}", Uuid::new_v4().simple());
        let sql = format!("PREPARE {stmt}(agtype) AS SELECT id::text,content::text,probability::text,confidence::text,alpha::text,beta::text,alpha0::text,beta0::text,created_at::text,last_activated_at::text,memory_type::text,project::text FROM ag_catalog.cypher('{g}', $$ MATCH (n:Belief) {filter} RETURN n.id,n.content,n.probability,n.confidence,n.alpha,n.beta,n.alpha0,n.beta0,n.created_at,n.last_activated_at,n.memory_type,n.project $$,$1) {BELIEF_RETURN_COLUMNS} ORDER BY trim(both '\"' from created_at::text)::timestamptz LIMIT {limit} OFFSET {offset}");
        let rows = age_query_rows(&client, &stmt, &sql, &params).await?;
        Ok((
            rows.iter()
                .map(belief_from_simple_row)
                .collect::<Result<_>>()?,
            total,
        ))
    }
}

#[test]
fn grace_period_cannot_round_down_to_immediate_deletion() {
    assert_eq!(retention_duration(0.0).unwrap(), chrono::Duration::zero());
    assert_eq!(
        retention_duration(f64::from_bits(1)).unwrap(),
        chrono::Duration::milliseconds(1)
    );
    assert!(retention_duration(0.001).unwrap() >= chrono::Duration::milliseconds(3600));
    assert_eq!(
        retention_duration(1.5).unwrap(),
        chrono::Duration::minutes(90)
    );
    assert!(retention_duration(f64::MAX).is_err());
}
