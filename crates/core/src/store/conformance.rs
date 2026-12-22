//! Transaction boundaries and closure required by the checked application contracts.
use super::*;
use anyhow::{ensure, Context};
use std::collections::{BTreeMap, HashSet};
use tokio_postgres::Transaction;

impl AgeStore {
    // GraphPaths.Returned: arbitrary mixtures of propagation relations, with
    // no depth bound and one result per identity. A nonempty cycle may reach
    // the seed; the inference engine separately clamps it.
    pub(super) async fn downstream_on(
        &self,
        client: &Client,
        seed: Uuid,
        causal_only: bool,
    ) -> Result<Vec<Belief>> {
        let g = &self.graph_name;
        let mut reached = BTreeMap::new();
        let mut expanded = HashSet::new();
        let mut frontier = vec![seed];
        while !frontier.is_empty() {
            frontier.retain(|id| expanded.insert(*id));
            if frontier.is_empty() {
                break;
            }
            let ids = frontier
                .iter()
                .map(|id| format!("'{id}'"))
                .collect::<Vec<_>>()
                .join(",");
            let labels = if causal_only {
                &["CAUSES"][..]
            } else {
                &["SUPPORTS", "CAUSES", "DEFEATS"][..]
            };
            let arms = labels.iter().map(|label| format!(
                "MATCH (s:Belief)-[:{label}]->(n:Belief) WHERE s.id IN [{ids}] RETURN n.id,n.content,n.probability,n.confidence,n.alpha,n.beta,n.alpha0,n.beta0,n.created_at,n.last_activated_at,n.memory_type,n.project"
            )).collect::<Vec<_>>().join(" UNION ");
            let sql = format!("SELECT id::text,content::text,probability::text,confidence::text,alpha::text,beta::text,alpha0::text,beta0::text,created_at::text,last_activated_at::text,memory_type::text,project::text FROM ag_catalog.cypher('{g}', $$ {arms} $$) {BELIEF_RETURN_COLUMNS}");
            frontier.clear();
            for row in client.query(&sql, &[]).await? {
                let belief = belief_from_row(&row)?;
                if !expanded.contains(&belief.id) {
                    frontier.push(belief.id);
                }
                reached.insert(belief.id, belief);
            }
        }
        Ok(reached.into_values().collect())
    }

    pub(super) async fn propagate_in(
        &self,
        tx: &Transaction<'_>,
        seed_id: Uuid,
    ) -> Result<Vec<(Uuid, Probability)>> {
        let seed = self
            .get_belief_on(tx.client(), seed_id)
            .await?
            .ok_or_else(|| anyhow::anyhow!("belief {seed_id} not found"))?;
        let mut downstream = self.downstream_on(tx.client(), seed_id, false).await?;
        let (learning_mass, _) = learning::overlay(&Self::active_reviews(tx).await?);
        let grounding = self.get_grounding_mass_all_on(tx.client()).await?;
        for belief in &mut downstream {
            belief.alpha0 += grounding.get(&belief.id).copied().unwrap_or(0.0);
            if let Some((a, b)) = learning_mass.get(&belief.id) {
                belief.alpha0 += a;
                belief.beta0 += b;
            }
        }
        let mut ids: Vec<_> = downstream.iter().map(|b| b.id).collect();
        ids.push(seed_id);
        let incoming = self.get_incoming_edges_on(tx.client(), &ids).await?;
        let edges = crate::strip_source_means(&incoming);
        let external = crate::external_means_from(&incoming, &ids);
        let updates = crate::inference::InferenceEngine::new().propagate_defeat(
            &seed,
            &downstream,
            &edges,
            &external,
        )?;
        let writes: Vec<_> = updates.iter().map(|&(id, (a, b))| (id, a, b)).collect();
        self.update_beliefs_beta_on(tx.client(), &writes).await?;
        updates
            .into_iter()
            .map(|(id, (a, b))| Ok((id, Probability::new(crate::graph::beta_mean(a, b))?)))
            .collect()
    }

    pub(crate) async fn propagate_locked(&self, seed_id: Uuid) -> Result<Vec<(Uuid, Probability)>> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let result = self.propagate_in(&tx, seed_id).await?;
        tx.commit().await?;
        Ok(result)
    }

    pub(crate) async fn decay_locked(&self, factor: f64, project: Option<&str>) -> Result<usize> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let beliefs = match project {
            Some(project) => {
                self.list_beliefs_by_project_on(tx.client(), project)
                    .await?
            }
            None => self.list_beliefs_on(tx.client()).await?,
        };
        let grounding = self.get_grounding_mass_all_on(tx.client()).await?;
        let updates = crate::inference::InferenceEngine::new().decay_all(
            &beliefs,
            chrono::Utc::now(),
            factor,
            &grounding,
        )?;
        let writes: Vec<_> = updates.into_iter().map(|(id, (a, b))| (id, a, b)).collect();
        self.update_beliefs_beta_on(tx.client(), &writes).await?;
        tx.commit().await?;
        Ok(writes.len())
    }

    pub(super) async fn ensure_candidate_identity_free(
        &self,
        tx: &Transaction<'_>,
        id: Uuid,
    ) -> Result<()> {
        let g = &self.graph_name;
        let nodes = tx.query(&format!("SELECT id::text FROM ag_catalog.cypher('{g}', $$ MATCH (n) WHERE n.id = '{id}' RETURN n.id $$) AS (id ag_catalog.agtype)"), &[]).await?;
        let reservation = tx
            .query_opt(
                "SELECT node_id FROM mimir_review_candidates WHERE node_id=$1",
                &[&id],
            )
            .await?;
        ensure!(
            nodes.is_empty() && reservation.is_none(),
            "generated candidate identity is already occupied"
        );
        Ok(())
    }

    pub async fn replace_document(
        &self,
        path: &str,
        chunks: &[DocumentChunk],
        vectors: &[Vec<f32>],
    ) -> Result<Vec<DocumentChunk>> {
        validate_document_batch(path, chunks, vectors)?;
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let old = self
            .get_chunk_ids_for_document_on(tx.client(), path)
            .await?;
        let drafts: Vec<_> = chunks.iter().map(|chunk| chunk.id).collect();
        let assigned: HashMap<Uuid, Uuid> = tx
            .query(
                "SELECT draft, gen_random_uuid() FROM unnest($1::uuid[]) AS drafts(draft)",
                &[&drafts],
            )
            .await?
            .into_iter()
            .map(|row| (row.get(0), row.get(1)))
            .collect();
        let proposed: HashSet<_> = assigned.values().copied().collect();
        ensure!(
            proposed.len() == chunks.len(),
            "duplicate PostgreSQL chunk identity"
        );
        let g = &self.graph_name;
        // Validate against existing chunk identities before deleting anything.
        for row in tx.query(&format!("SELECT id::text FROM ag_catalog.cypher('{g}', $$ MATCH (c:DocumentChunk) RETURN c.id $$) AS (id ag_catalog.agtype)"), &[]).await? {
            let id = Uuid::parse_str(row.get(0))?;
            ensure!(!proposed.contains(&id), "generated chunk identity is already occupied");
        }
        let affected = self
            .detach_document_chunks_on(tx.client(), &old, true)
            .await?;
        self.delete_chunk_embeddings_on(tx.client(), &old).await?;
        let mut published = Vec::with_capacity(chunks.len());
        for (chunk, vector) in chunks.iter().zip(vectors) {
            let mut chunk = chunk.clone();
            chunk.id = assigned[&chunk.id];
            chunk.parent_id = chunk
                .parent_id
                .map(|parent| {
                    assigned
                        .get(&parent)
                        .copied()
                        .context("document parent must belong to the replacement")
                })
                .transpose()?;
            self.insert_document_chunk_on(tx.client(), &chunk).await?;
            self.insert_chunk_embedding_on(tx.client(), chunk.id, vector)
                .await?;
            published.push(chunk);
        }
        self.recompute_learning(&tx, None, affected).await?;
        tx.commit().await?;
        Ok(published)
    }

    pub async fn clear_document(&self, path: &str) -> Result<usize> {
        let mut client = self.client.lock().await;
        let tx = locked_learning_transaction(&mut client).await?;
        let old = self
            .get_chunk_ids_for_document_on(tx.client(), path)
            .await?;
        let affected = self
            .detach_document_chunks_on(tx.client(), &old, true)
            .await?;
        self.delete_chunk_embeddings_on(tx.client(), &old).await?;
        self.recompute_learning(&tx, None, affected).await?;
        tx.commit().await?;
        Ok(old.len())
    }
}

fn validate_document_batch(
    path: &str,
    chunks: &[DocumentChunk],
    vectors: &[Vec<f32>],
) -> Result<()> {
    ensure!(
        chunks.len() == vectors.len(),
        "document embedding count does not match chunks"
    );
    let mut ids = HashSet::new();
    for chunk in chunks {
        ensure!(
            chunk.document_path == path,
            "replacement contains a different document"
        );
        ensure!(ids.insert(chunk.id), "duplicate generated chunk identity");
    }
    if let Some(first) = vectors.first() {
        ensure!(!first.is_empty(), "document embeddings must be nonempty");
        ensure!(
            vectors.iter().all(|v| v.len() == first.len()),
            "inconsistent document embedding dimensions"
        );
        ensure!(
            vectors.iter().flatten().all(|value| value.is_finite()),
            "document embeddings must contain only finite numbers"
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use isolation::SeedLegacyBeliefs;
    #[allow(dead_code)] // Test-only adapter for the shared integration guard.
    mod isolation {
        use crate as mimir_core;
        include!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/support/isolation.rs"
        ));
    }

    #[test]
    fn unscoped_batch_preserves_per_seed_order_on_all_four_node_graphs() {
        let nodes = [1, 2, 3, 4].map(Uuid::from_u128);
        // Compare with a separate fixed point for each seed. Include cycles,
        // shared descendants, reversed seed priority and isolated nodes.
        for mask in 0u32..(1 << 12) {
            let mut links = HashMap::<Uuid, Vec<Uuid>>::new();
            let mut bit = 1;
            for &from in &nodes {
                for &to in &nodes {
                    if from != to {
                        if mask & bit != 0 {
                            links.entry(from).or_default().push(to);
                        }
                        bit <<= 1;
                    }
                }
            }
            for seeds in [[nodes[0], nodes[1]], [nodes[1], nodes[0]]] {
                let mut expected = Vec::new();
                for seed in seeds {
                    let mut reached = std::collections::BTreeSet::from([seed]);
                    loop {
                        let before = reached.len();
                        for (from, children) in &links {
                            if reached.contains(from) {
                                reached.extend(children.iter().copied());
                            }
                        }
                        if reached.len() == before {
                            break;
                        }
                    }
                    for id in reached {
                        if !seeds.contains(&id) && !expected.contains(&id) {
                            expected.push(id);
                        }
                    }
                }
                assert_eq!(
                    crate::unscoped_descendants(&seeds, links.clone()),
                    expected,
                    "mask {mask}"
                );
            }
        }
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn retrieval_refreshes_after_provider_then_pins_one_snapshot() -> Result<()> {
        struct Writer {
            reader: std::sync::Arc<tokio::sync::Mutex<tokio_postgres::Client>>,
            store: AgeStore,
            project: String,
        }
        impl crate::embed::EmbeddingProvider for Writer {
            fn embed<'a>(&'a self, _: &'a [String]) -> crate::embed::EmbedFuture<'a> {
                Box::pin(async move {
                    assert!(self.reader.try_lock().is_ok());
                    self.store
                        .insert_belief(&Belief::new_in_project(
                            "snapshot during provider".into(),
                            0.7,
                            0.7,
                            self.project.clone(),
                        )?)
                        .await?;
                    anyhow::bail!("forced provider failure")
                })
            }
        }
        let config = isolation::fixture().database_config();
        let connect =
            async || AgeStore::new(crate::db::connect(&config).await?, config.dbname.clone());
        let project = format!("snapshot-{}", Uuid::new_v4());
        let store = connect().await?;
        let writer = connect().await?;
        let provider = Writer {
            reader: store.client.clone(),
            store: connect().await?,
            project: project.clone(),
        };
        let service = crate::MimirService {
            store,
            inference: crate::InferenceEngine::new(),
            embeddings: Some(Box::new(provider)),
            retirement_grace_hours: None,
        };
        let seed = writer
            .insert_belief(&Belief::new_in_project(
                "snapshot seed".into(),
                0.7,
                0.7,
                project.clone(),
            )?)
            .await?
            .id;
        let read = service.with_retrieval("snapshot", Some(&project), async |client, rows| {
            let owners: Vec<_> = rows.beliefs.iter().map(|b| b.id).collect();
            assert!(AgeStore::hydrate(client, &owners)
                .await?
                .iter()
                .any(|b| b.content == "snapshot during provider"));
            let late = writer
                .insert_belief(&Belief::new_in_project(
                    "snapshot late".into(),
                    0.7,
                    0.7,
                    project.clone(),
                )?)
                .await?
                .id;
            writer
                .insert_edge(&Edge::new(seed, late, EdgeType::Supports, 0.7)?)
                .await?;
            let view = service
                .store
                .list_beliefs_by_project_on(client, &project)
                .await?;
            assert!(!view.iter().any(|b| b.id == late));
            let answer = service
                .rank_snapshot(client, "snapshot", 10, Some(&project), None, rows)
                .await?;
            assert!(answer.beliefs.iter().any(|b| b.id == seed));
            assert!(!answer.beliefs.iter().any(|b| b.id == late));
            Ok(late)
        });
        let late = tokio::time::timeout(std::time::Duration::from_secs(30), read).await??;
        let blank = service.query_relevant("", 10, Some(&project), None).await?;
        assert!(blank.beliefs.is_empty());
        // Repeat the same lexical search without another provider-side insert.
        let mut service = service;
        service.embeddings = None;
        let next = service
            .query_relevant("snapshot", 10, Some(&project), None)
            .await?;
        assert!(next.beliefs.iter().any(|b| b.id == late));
        writer.delete_project(&project).await?;
        Ok(())
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn unscoped_batch_matches_individual_database_closures() -> Result<()> {
        let config = isolation::fixture().database_config();
        let store = AgeStore::new(crate::db::connect(&config).await?, config.dbname)?;
        let project = format!("retrieval-{}", Uuid::new_v4());
        let mut ids = Vec::new();
        for n in 0..7 {
            ids.push(
                store
                    .insert_belief(&Belief::new_in_project(
                        format!("path {n}"),
                        0.6,
                        0.6,
                        project.clone(),
                    )?)
                    .await?
                    .id,
            );
        }
        for (a, b, label) in [
            (0, 2, EdgeType::Supports),
            (2, 3, EdgeType::Causes),
            (3, 4, EdgeType::Defeats),
            (1, 4, EdgeType::Supports),
            (1, 5, EdgeType::Causes),
            (0, 6, EdgeType::Contradicts),
        ] {
            store
                .insert_edge(&Edge::new(ids[a], ids[b], label, 0.7)?)
                .await?;
        }
        let links = store.retrieval_links().await?;
        for seeds in [[ids[0], ids[1]], [ids[1], ids[0]]] {
            let mut seen = HashSet::from(seeds);
            let mut expected = vec![];
            for seed in seeds {
                for row in store.get_downstream_beliefs(seed).await? {
                    if seen.insert(row.id) {
                        expected.push(row.id);
                    }
                }
            }
            assert_eq!(expected.len(), 4);
            assert!(!expected.contains(&ids[6]));
            assert_eq!(crate::unscoped_descendants(&seeds, links.clone()), expected);
        }
        store.delete_project(&project).await?;
        Ok(())
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn backfill_rechecks_selection_and_rolls_back_a_late_failure() -> Result<()> {
        let config = isolation::fixture().database_config();
        let store = AgeStore::new(crate::db::connect(&config).await?, config.dbname)?;
        let project = format!("backfill-fixture-{}", Uuid::new_v4());
        let mut ids = Vec::new();
        for label in ["one", "two"] {
            ids.push(
                store
                    .insert_belief(&Belief::new_in_project(
                        label.into(),
                        0.8,
                        0.7,
                        project.clone(),
                    )?)
                    .await?
                    .id,
            );
        }
        let before = store.missing_vectors().await?;
        let mut batch: Vec<_> = before
            .clone()
            .into_iter()
            .map(|(id, text)| (id, text, vec![1.0, 0.0]))
            .collect();
        ensure!(
            ids.iter().all(|id| before.contains_key(id)),
            "missing selection lost its sources"
        );
        batch.last_mut().unwrap().2.clear();
        ensure!(
            store.publish_missing_vectors(&batch).await.is_err(),
            "empty vector accepted"
        );
        ensure!(
            store.missing_vectors().await? == before,
            "part of a failed backfill became visible"
        );
        batch.last_mut().unwrap().2 = vec![1.0, 0.0];
        store.delete_belief(ids[0]).await?;
        ensure!(
            store.publish_missing_vectors(&batch).await.is_err(),
            "deleted source accepted"
        );
        let stored = store.list_embedded_belief_ids().await?;
        ensure!(
            ids.iter().all(|id| !stored.contains(id)),
            "revoked batch published vectors"
        );
        // The watcher owns independent repairs. Revoking the first job
        // must not veto the second, or rewrite a later valid receipt.
        let jobs = vec![(ids[0], "one".into()), (ids[1], "two".into())];
        let replies = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let mut stale = jobs.clone();
        stale[1].1 = "outdated".into();
        assert_eq!(store.publish_repairs(&stale, &replies).await?, 0);
        assert_eq!(store.publish_repairs(&jobs, &replies).await?, 1);
        assert_eq!(store.publish_repairs(&jobs, &replies).await?, 0);
        assert!(store.current_receipt(ids[1], "two").await?);
        assert!(!store.list_embedded_belief_ids().await?.contains(&ids[0]));
        store.delete_belief(ids[1]).await?;
        Ok(())
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn only_current_vectors_participate_in_search_and_coverage() -> Result<()> {
        let config = isolation::fixture().database_config();
        let store = AgeStore::new(crate::db::connect(&config).await?, config.dbname)?;
        let row = store
            .insert_belief(&Belief::new_in_project(
                "receipt source".into(),
                0.8,
                0.7,
                format!("receipt-{}", Uuid::new_v4()),
            )?)
            .await?;
        for mutation in [
            "encoder_revision=NULL",
            "encoder_revision='old'",
            "input_digest='stale'",
            "output_digest=NULL",
            "embedding='[0,1]'",
            "embedding='[0,0]', output_digest=encode(sha256(vector_send('[0,0]'::vector)),'hex')",
        ] {
            store.publish_current_vector(&row, &[1.0, 0.0]).await?;
            assert!(store.current_receipt(row.id, &row.content).await?);
            assert!(!store.current_receipt(row.id, "changed text").await?);
            assert!(!store.missing_vectors().await?.contains_key(&row.id));
            {
                let client = store.client.lock().await;
                let rank = || {
                    store.rank_eligible_belief_vectors_on(
                        &client,
                        &[1.0, 0.0],
                        std::slice::from_ref(&row),
                    )
                };
                let owners = [row.id];
                let compact = || store.rank_projection(&client, &[1.0, 0.0], &owners);
                assert!(AgeStore::projection_current(&client).await?);
                assert_eq!(compact().await?, vec![row.id]);
                assert_eq!(rank().await?, vec![row.id]);
                client
                    .execute(
                        &format!(
                            "UPDATE public.belief_embeddings SET {mutation} WHERE belief_id=$1"
                        ),
                        &[&row.id],
                    )
                    .await?;
                assert!(rank().await?.is_empty());
                assert!(compact().await?.is_empty());
            }
            assert!(store.missing_vectors().await?.contains_key(&row.id));
        }
        store.delete_belief(row.id).await?;
        Ok(())
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn projection_observes_graph_replacement_and_rollback() -> Result<()> {
        let config = isolation::fixture().database_config();
        let store = AgeStore::new(crate::db::connect(&config).await?, config.dbname)?;
        let scope = Uuid::new_v4().to_string();
        let row = store
            .insert_belief(&Belief::new_in_project(
                r#"projection 漢字 \ ""#.into(),
                0.6,
                0.8,
                scope.clone(),
            )?)
            .await?;
        store.publish_current_vector(&row, &[1., 0.]).await?;
        store.update_belief_beta(row.id, 3., 1.).await?;
        {
            let mut client = store.client.lock().await;
            let tx = client.transaction().await?;
            assert!(AgeStore::projection_current(tx.client()).await?);
            let loaded = AgeStore::hydrate(tx.client(), &[row.id]).await?;
            assert_eq!(loaded[0].content, row.content);
            assert_eq!(loaded[0].probability.value(), 0.75);
            // Simulate a session that predates the projection.
            tx.query(
                &format!(
                    "SELECT * FROM ag_catalog.cypher('{}',$$ MATCH (n:Belief {{id:'{}'}})
                SET n.content='changed' RETURN n.id $$) AS (id text)",
                    store.graph_name, row.id
                ),
                &[],
            )
            .await?;
            assert!(!AgeStore::projection_current(tx.client()).await?);
            AgeStore::sync_search(tx.client()).await?;
            assert!(AgeStore::projection_current(tx.client()).await?);
            assert!(store
                .rank_projection(tx.client(), &[1., 0.], &[row.id])
                .await?
                .is_empty());
            tx.rollback().await?;
            assert!(AgeStore::projection_current(&client).await?);
            assert_eq!(
                store.rank_projection(&client, &[1., 0.], &[row.id]).await?,
                vec![row.id]
            );
        }
        store.delete_belief(row.id).await?;
        assert!(AgeStore::projection_current(&*store.client.lock().await).await?);
        Ok(())
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn retirement_grace_and_batch_rollback() -> Result<()> {
        let config = isolation::fixture().database_config();
        let store = AgeStore::new(crate::db::connect(&config).await?, config.dbname)?;
        let project = format!("retirement-fixture-{}", Uuid::new_v4());
        let source = store
            .insert_belief(&Belief::new_in_project(
                "defeater".into(),
                0.9,
                0.8,
                project.clone(),
            )?)
            .await?;
        let mut targets = Vec::new();
        for label in ["first defeated belief", "second defeated belief"] {
            let target = store
                .insert_belief(&Belief::new_in_project(
                    label.into(),
                    0.1,
                    0.8,
                    project.clone(),
                )?)
                .await?;
            store
                .insert_edge(&Edge::new(source.id, target.id, EdgeType::Defeats, 1.0)?)
                .await?;
            targets.push(target.id);
        }
        let threshold = Probability::new(0.3)?;
        let recent = store.sweep_defeated(Some(&project), threshold, 1.0).await?;
        ensure!(recent == 0, "new defeats must receive the configured grace");
        if let Ok(mut client) = store.client.try_lock() {
            let fixture = client.transaction().await?;
            fixture.batch_execute(
                "CREATE SEQUENCE mimir_test_delete_order;
                 CREATE FUNCTION mimir_test_second_retirement() RETURNS trigger LANGUAGE plpgsql AS $$
                 BEGIN
                   IF nextval('mimir_test_delete_order') = 2 THEN
                     RAISE EXCEPTION 'fixture rejects second retirement';
                   END IF;
                   RETURN NULL;
                 END $$;
                 CREATE TRIGGER mimir_test_second_retirement BEFORE DELETE ON belief_embeddings
                 FOR EACH STATEMENT EXECUTE FUNCTION mimir_test_second_retirement();"
            ).await?;
            fixture.commit().await?;
        } else {
            anyhow::bail!("retirement fixture client unexpectedly in use");
        }
        let result = store.sweep_defeated(Some(&project), threshold, 0.0).await;
        let error = store
            .client
            .lock()
            .await
            .batch_execute(
                "DROP TRIGGER mimir_test_second_retirement ON belief_embeddings;
             DROP FUNCTION mimir_test_second_retirement();
             DROP SEQUENCE mimir_test_delete_order;",
            )
            .await;
        error?;
        ensure!(result.unwrap_err().chain().any(|cause| cause
            .to_string()
            .contains("fixture rejects second retirement")));
        for target in targets {
            ensure!(
                store.get_belief(target).await?.is_some(),
                "retirement rollback must restore every target"
            );
        }
        ensure!(store.sweep_defeated(Some(&project), threshold, 0.0).await? == 2);
        Ok(())
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn experience_history_observes_both_version_lists_together() -> Result<()> {
        use serde_json::json;

        let config = isolation::fixture().database_config();
        let mut writer = crate::db::connect(&config).await?;
        let reader = crate::db::connect(&config).await?;
        let reader_pid: i32 = reader
            .query_one("SELECT pg_backend_pid()", &[])
            .await?
            .get(0);
        let store = AgeStore::new(reader, config.dbname.clone())?;
        let observer = crate::db::connect(&config).await?;
        let tx = writer.transaction().await?;
        let id: Uuid = tx
            .query_one(
                "INSERT INTO mimir_experiences(project,revision,review_revision,reviewed_revision)
             VALUES ('history-fixture',1,1,1) RETURNING id",
                &[],
            )
            .await?
            .get(0);
        tx.execute(
            "INSERT INTO mimir_experience_versions(experience_id,revision,payload)
                    VALUES($1,1,'{\"legacy_experience\":[1,null,true]}'::jsonb)",
            &[&id],
        )
        .await?;
        tx.execute("INSERT INTO mimir_review_versions(experience_id,revision,experience_revision,payload)
                    VALUES($1,1,1,'{\"experience_revision\":1,\"candidates\":[{\"kind\":\"pattern\"}],\"legacy_review\":{\"note\":\"first\"}}'::jsonb)", &[&id]).await?;
        tx.commit().await?;

        let before = store.experience_history(id).await?;
        let tx = writer.transaction().await?;
        tx.batch_execute("LOCK TABLE mimir_review_versions IN ACCESS EXCLUSIVE MODE")
            .await?;
        let current_source = json!({
            "id": id, "project": "history-fixture", "context": "test history concurrency",
            "action": "correct the observed event", "outcome": "unknown",
            "evidence": ["process exited"]
        });
        let current_review = json!({
            "experience_id": id, "experience_revision": 2, "reviewer": "fixture",
            "rationale": "review the corrected observation", "candidates":[{"kind":"pattern","key":"restart","situation":"old process","approach":"restart"}]
        });
        // Leave valid current payloads for subsequent tests that read the
        // live ledger. The old rows still exercise schema-independent history.
        tx.execute(
            "INSERT INTO mimir_experience_versions(experience_id,revision,payload)
                    VALUES($1,2,$2::text::jsonb)",
            &[&id, &current_source.to_string()],
        )
        .await?;
        tx.execute(
            "INSERT INTO mimir_review_versions(experience_id,revision,experience_revision,payload)
                    VALUES($1,2,2,$2::text::jsonb)",
            &[&id, &current_review.to_string()],
        )
        .await?;
        tx.execute(
            "UPDATE mimir_experiences SET revision=2,review_revision=2,reviewed_revision=2
                    WHERE id=$1",
            &[&id],
        )
        .await?;

        let mut reading = std::pin::pin!(store.experience_history(id));
        // With two SELECTs, the experience read finishes before the review
        // SELECT waits on this lock. Commit the new versions at that boundary.
        tokio::select! {
            finished = &mut reading => anyhow::bail!("history returned before the writer released its lock: {finished:?}"),
            blocked = async {
                loop {
                    let row = observer.query_one(
                        "SELECT cardinality(pg_blocking_pids($1)) > 0",
                        &[&reader_pid],
                    ).await?;
                    if row.get::<_, bool>(0) {
                        return Ok::<(), tokio_postgres::Error>(());
                    }
                }
            } => blocked?,
        }
        tx.commit().await?;
        let during = reading.await?;
        let after = store.experience_history(id).await?;
        ensure!(
            during == before || during == after,
            "history combined different database views: {during}"
        );
        for key in ["experiences", "reviews"] {
            let entries = after[key].as_array().expect("history array");
            ensure!(entries.len() == 2);
            ensure!(entries[0]["revision"] == 1 && entries[1]["revision"] == 2);
            ensure!(entries.iter().all(|entry| entry["created_at"].is_string()));
        }
        ensure!(
            after["experiences"][0]["payload"] == json!({"legacy_experience": [1, null, true]})
        );
        ensure!(
            after["reviews"][0]["payload"]
                == json!({"experience_revision": 1, "candidates":[{"kind":"pattern"}],"legacy_review": {"note": "first"}})
        );
        ensure!(after["reviews"][1]["payload"] == current_review);

        let unknown: Uuid = observer
            .query_one("SELECT gen_random_uuid()", &[])
            .await?
            .get(0);
        ensure!(
            store.experience_history(unknown).await? == json!({"experiences": [], "reviews": []})
        );
        Ok(())
    }

    #[test]
    fn document_admission_checks_count_shape_path_and_duplicate_id() {
        let chunk = DocumentChunk::new("document".into(), vec![], "text".into(), None, None);
        assert!(validate_document_batch(
            "document",
            std::slice::from_ref(&chunk),
            &[vec![1.0, 0.0]]
        )
        .is_ok());
        assert!(validate_document_batch("document", std::slice::from_ref(&chunk), &[]).is_err());
        for vector in [vec![], vec![f32::INFINITY], vec![f32::NAN]] {
            assert!(
                validate_document_batch("document", std::slice::from_ref(&chunk), &[vector])
                    .is_err()
            );
        }
        assert!(
            validate_document_batch("other", std::slice::from_ref(&chunk), &[vec![1.0]]).is_err()
        );
        assert!(validate_document_batch(
            "document",
            &[chunk.clone(), chunk.clone()],
            &[vec![1.0], vec![1.0]]
        )
        .is_err());
        let mut second = chunk.clone();
        second.id = Uuid::new_v4();
        assert!(validate_document_batch(
            "document",
            &[chunk, second],
            &[vec![1.0], vec![1.0, 2.0]]
        )
        .is_err());
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn document_search_ranks_visible_indexed_passages_before_limiting() {
        struct Provider(Vec<Vec<f32>>);
        impl crate::embed::EmbeddingProvider for Provider {
            fn embed<'a>(&'a self, _texts: &'a [String]) -> crate::embed::EmbedFuture<'a> {
                Box::pin(async move { Ok(self.0.clone()) })
            }
        }
        let fixture = isolation::fixture();
        let mut service = crate::MimirService::connect(&crate::config::Config {
            database: fixture.database_config(),
            embeddings: None,
            llm: None,
            judge: None,
            email: None,
            retirement: None,
        })
        .await
        .unwrap();
        service.embeddings = Some(Box::new(Provider(vec![vec![1.0, 0.0]])));
        let project = format!("document-search-{}", Uuid::new_v4());
        let path = format!("/fixture/{project}.md");
        let store = &service.store;
        let mut root = DocumentChunk::new(
            path.clone(),
            vec![],
            "parent passage".into(),
            None,
            Some(project.clone()),
        );
        let child = DocumentChunk::new(
            path.clone(),
            vec!["Child".into()],
            "closest scoped passage".into(),
            Some(root.id),
            Some(project.clone()),
        );
        let zero = DocumentChunk::new(
            path.clone(),
            vec![],
            "unrankable passage".into(),
            None,
            Some(project.clone()),
        );
        let published = store
            .replace_document(
                &path,
                &[root.clone(), child, zero],
                &[vec![0.0, 1.0], vec![1.0, 0.0], vec![0.0, 0.0]],
            )
            .await
            .unwrap();
        root.project = None;
        root.document_path = format!("{path}-global");
        let global = store
            .replace_document(
                &root.document_path,
                std::slice::from_ref(&root),
                &[vec![1.0, 0.0]],
            )
            .await
            .unwrap();
        let foreign = DocumentChunk::new(
            format!("{path}-foreign"),
            vec![],
            "foreign".into(),
            None,
            Some("foreign".into()),
        );
        let foreign = store
            .replace_document(
                &foreign.document_path,
                std::slice::from_ref(&foreign),
                &[vec![-1.0, 0.0]],
            )
            .await
            .unwrap();
        let orphan = {
            let client = store.client.lock().await;
            client
                .query_one("SELECT gen_random_uuid()", &[])
                .await
                .unwrap()
                .get::<_, Uuid>(0)
        };
        store
            .insert_chunk_embedding(orphan, &[1.0, 0.0])
            .await
            .unwrap();

        let scoped = service
            .query_document("retention", Some(&project), None)
            .await
            .unwrap();
        assert_eq!(
            scoped.iter().map(|hit| hit.id.as_str()).collect::<Vec<_>>(),
            [published[1].id.to_string(), published[0].id.to_string()]
        );
        assert_eq!(scoped[0].parent_content.as_deref(), Some("parent passage"));
        let limited = service
            .query_document("retention", Some(&project), Some(1))
            .await
            .unwrap();
        assert_eq!(limited.len(), 1);
        assert_eq!(limited[0].id, scoped[0].id);
        let unscoped = service
            .query_document("retention", None, None)
            .await
            .unwrap();
        for hidden in [orphan, published[2].id] {
            assert!(!unscoped.iter().any(|hit| hit.id == hidden.to_string()));
        }
        for visible in [global[0].id, foreign[0].id] {
            assert!(unscoped.iter().any(|hit| hit.id == visible.to_string()));
        }
        assert!(service
            .query_document("retention", Some("absent project"), None)
            .await
            .unwrap()
            .is_empty());

        for response in [
            vec![],
            vec![vec![0.0, 0.0]],
            vec![vec![f32::NAN]],
            vec![vec![1.0], vec![2.0]],
        ] {
            service.embeddings = Some(Box::new(Provider(response)));
            let error = service
                .query_document("retention", Some(&project), None)
                .await
                .unwrap_err();
            assert!(error
                .to_string()
                .contains("must return one finite, nonzero vector"));
        }
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn document_reload_rolls_back_late_failure_and_never_adds_evidence() {
        struct FixtureEmbedder;
        impl crate::embed::EmbeddingProvider for FixtureEmbedder {
            fn embed<'a>(&'a self, texts: &'a [String]) -> crate::embed::EmbedFuture<'a> {
                Box::pin(async move { Ok(vec![vec![1.0, 0.0]; texts.len()]) })
            }
        }

        let fixture = isolation::fixture();
        let mut service = crate::MimirService::connect(&crate::config::Config {
            database: fixture.database_config(),
            embeddings: None,
            llm: None,
            judge: None,
            email: None,
            retirement: None,
        })
        .await
        .unwrap();
        let project = format!("document-reload-{}", Uuid::new_v4());
        let path = fixture.root.join(format!("{project}.md"));
        let path = path.to_str().unwrap();
        std::fs::write(path, "# Retention\nKeep backups for 30 days.\n").unwrap();
        let belief = service
            .seed_legacy_belief_in_project(
                "Keep backups for 30 days.",
                0.5,
                0.0,
                &project,
                MemoryType::Fact,
            )
            .await
            .unwrap();
        service
            .store
            .insert_belief_embedding(belief.id, &[1.0, 0.0])
            .await
            .unwrap();
        service.embeddings = Some(Box::new(FixtureEmbedder));
        assert_eq!(
            service.load_document(path, Some(&project)).await.unwrap(),
            1
        );

        let store = &service.store;
        let old = store.get_chunk_ids_for_document(path).await.unwrap()[0];
        let sources = || async { store.get_evidence_for_beliefs(&[belief.id]).await.unwrap() };
        let probability = || async {
            store
                .get_belief(belief.id)
                .await
                .unwrap()
                .unwrap()
                .probability
        };
        let has_vector = |id: Uuid| async move {
            let client = store.client.lock().await;
            client
                .query_one(
                    "SELECT EXISTS (SELECT 1 FROM chunk_embeddings WHERE chunk_id=$1)",
                    &[&id],
                )
                .await
                .unwrap()
                .get::<_, bool>(0)
        };
        assert!(
            sources().await.is_empty(),
            "identical vectors must not create evidence"
        );
        store
            .insert_evidence(old, belief.id, Probability::new(1.0).unwrap())
            .await
            .unwrap();
        let grounded = probability().await;
        assert!(grounded.value() > belief.probability.value());

        std::fs::write(path, "# Retention revised\nKeep backups for 60 days.\n").unwrap();
        {
            let client = store.client.lock().await;
            client.batch_execute("CREATE FUNCTION mimir_test_reject_chunk_vector() RETURNS trigger LANGUAGE plpgsql AS $$ BEGIN RAISE EXCEPTION 'fixture chunk vector rejected'; END $$; CREATE TRIGGER mimir_test_reject_chunk_vector BEFORE INSERT ON chunk_embeddings FOR EACH STATEMENT EXECUTE FUNCTION mimir_test_reject_chunk_vector()").await.unwrap();
        }
        let failed = service
            .load_document(path, Some(&project))
            .await
            .unwrap_err();
        {
            let client = store.client.lock().await;
            client.batch_execute("DROP TRIGGER mimir_test_reject_chunk_vector ON chunk_embeddings; DROP FUNCTION mimir_test_reject_chunk_vector()").await.unwrap();
        }
        assert!(failed.chain().any(|cause| cause
            .downcast_ref::<tokio_postgres::Error>()
            .and_then(tokio_postgres::Error::as_db_error)
            .is_some_and(|detail| detail.message() == "fixture chunk vector rejected")));
        assert_eq!(
            store.get_chunk_ids_for_document(path).await.unwrap(),
            vec![old]
        );
        assert!(has_vector(old).await);
        assert_eq!(sources().await, vec![(belief.id, old, 1.0)]);
        assert_eq!(probability().await, grounded);

        assert_eq!(
            service.load_document(path, Some(&project)).await.unwrap(),
            1
        );
        let replacement = store.get_chunk_ids_for_document(path).await.unwrap()[0];
        assert_ne!(replacement, old);
        assert!(has_vector(replacement).await);
        assert!(!has_vector(old).await);
        assert!(sources().await.is_empty());
        assert_eq!(probability().await, belief.probability);

        store
            .insert_evidence(replacement, belief.id, Probability::new(1.0).unwrap())
            .await
            .unwrap();
        assert_eq!(service.clear_document(path).await.unwrap(), 1);
        assert!(!has_vector(replacement).await);
        assert_eq!(probability().await, belief.probability);

        let drafts = crate::documents::parse_markdown(
            "# Policy\nParent text.\n\n## Detail\nChild text.\n",
            path,
            Some(&project),
        );
        assert_eq!(drafts.len(), 2);
        let published = store
            .replace_document(path, &drafts, &[vec![1.0, 0.0], vec![0.0, 1.0]])
            .await
            .unwrap();
        for (draft, stored) in drafts.iter().zip(&published) {
            assert_ne!(stored.id, draft.id);
            assert!(has_vector(stored.id).await);
            assert!(!has_vector(draft.id).await);
        }
        let child = store
            .get_chunk_by_id(published[1].id)
            .await
            .unwrap()
            .unwrap();
        assert_eq!(child.parent_id, Some(published[0].id));
        assert_eq!(service.clear_document(path).await.unwrap(), 2);
        // The fixture also owns the legacy belief and its two-dimensional vector.
        assert!(service.delete_belief(belief.id).await.unwrap());
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn all_belief_creation_helpers_require_prepared_support() -> Result<()> {
        use crate::graph::MemoryType;
        struct Provider(Option<Vec<f32>>);
        impl crate::embed::EmbeddingProvider for Provider {
            fn embed<'a>(&'a self, texts: &'a [String]) -> crate::embed::EmbedFuture<'a> {
                Box::pin(async move {
                    let vector = self.0.as_ref().context("fixture embedding failed")?;
                    Ok(vec![vector.clone(); texts.len()])
                })
            }
        }
        async fn create(
            service: &crate::MimirService,
            kind: &str,
            project: &str,
            passage: Uuid,
        ) -> Result<Belief> {
            let content = format!("{project}: backups are kept for 30 days");
            match kind {
                "global" => {
                    service
                        .add_belief(&content, 0.6, 0.3, MemoryType::Fact, passage)
                        .await
                }
                "project" => {
                    service
                        .add_belief_in_project(
                            &content,
                            0.6,
                            0.3,
                            project,
                            MemoryType::Fact,
                            passage,
                        )
                        .await
                }
                "independent" => {
                    service
                        .add_independent_belief(
                            Belief::new_in_project(content, 0.6, 0.3, project.into())?,
                            &crate::learning::IndependentProvenance {
                                basis: crate::learning::IndependentBasis::Document,
                                reference: "fixture retention policy".into(),
                            },
                            passage,
                        )
                        .await
                }
                _ => unreachable!(),
            }
        }
        let mut service = crate::MimirService::connect(&crate::config::Config {
            database: isolation::fixture().database_config(),
            embeddings: None,
            llm: None,
            judge: None,
            email: None,
            retirement: None,
        })
        .await?;
        let project = format!("helper-publication-{}", Uuid::new_v4());
        let path = format!("/fixture/{project}.md");
        let chunks = [
            DocumentChunk::new(
                path.clone(),
                vec![],
                "Backups are kept for 30 days.".into(),
                None,
                None,
            ),
            DocumentChunk::new(
                path.clone(),
                vec![],
                "An unselected similar passage.".into(),
                None,
                None,
            ),
        ];
        let passages = service
            .store
            .replace_document(&path, &chunks, &[vec![1.0, 0.0], vec![1.0, 0.0]])
            .await?;
        let kinds = ["global", "project", "independent"];
        for configuration in [
            None,
            Some(None),
            Some(Some(vec![])),
            Some(Some(vec![f32::NAN])),
        ] {
            service.embeddings = configuration.map(|vector| {
                Box::new(Provider(vector)) as Box<dyn crate::embed::EmbeddingProvider>
            });
            for kind in kinds {
                let error = create(&service, kind, &project, passages[0].id)
                    .await
                    .unwrap_err();
                assert!(
                    format!("{error:#}").contains("No belief was saved")
                        || format!("{error:#}").contains("no belief was saved")
                );
                assert!(!service
                    .store
                    .list_beliefs()
                    .await?
                    .iter()
                    .any(|belief| belief.content.contains(&project)));
            }
        }
        service.embeddings = Some(Box::new(Provider(Some(vec![1.0, 0.0]))));
        for kind in kinds {
            let saved = create(&service, kind, &project, passages[0].id).await?;
            assert_eq!(saved.probability.value(), 0.6);
            assert_eq!(saved.confidence.value(), 0.3);
            assert_eq!(
                service.store.get_evidence_for_beliefs(&[saved.id]).await?,
                vec![(saved.id, passages[0].id, 0.0)]
            );
            let client = service.store.client.lock().await;
            assert!(client
                .query_one(
                    "SELECT EXISTS(SELECT 1 FROM belief_embeddings WHERE belief_id=$1)",
                    &[&saved.id]
                )
                .await?
                .get::<_, bool>(0));
            drop(client);
            assert!(service.delete_belief(saved.id).await?);
        }
        service.clear_document(&path).await?;
        Ok(())
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn belief_preparation_and_publication_failures_leave_no_partial_belief() {
        struct Provider {
            fail: bool,
        }
        impl crate::embed::EmbeddingProvider for Provider {
            fn embed<'a>(&'a self, texts: &'a [String]) -> crate::embed::EmbedFuture<'a> {
                Box::pin(async move {
                    if self.fail {
                        anyhow::bail!("fixture embedding failed");
                    }
                    Ok(vec![vec![1.0, 0.0]; texts.len()])
                })
            }
        }
        let cfg = isolation::fixture().database_config();
        let mut service = crate::MimirService::connect(&crate::config::Config {
            database: cfg,
            embeddings: None,
            llm: None,
            judge: None,
            email: None,
            retirement: None,
        })
        .await
        .unwrap();
        let project = format!("prepared-belief-{}", Uuid::new_v4());
        let path = format!("/fixture/{project}.md");
        let source = DocumentChunk::new(
            path.clone(),
            vec![],
            "Backups are kept for 30 days.".into(),
            None,
            Some(project.clone()),
        );
        let source = service
            .store
            .replace_document(&path, std::slice::from_ref(&source), &[vec![1.0, 0.0]])
            .await
            .unwrap()
            .remove(0);
        let draft = || {
            Belief::new_in_project(
                "Backups are kept for 30 days.".into(),
                0.6,
                0.3,
                project.clone(),
            )
            .unwrap()
        };

        service.embeddings = Some(Box::new(Provider { fail: true }));
        assert!(service
            .publish_supported_belief(draft(), None, source.id)
            .await
            .is_err());
        assert!(!service
            .store
            .list_beliefs()
            .await
            .unwrap()
            .iter()
            .any(|belief| belief.project.as_deref() == Some(project.as_str())));

        service.embeddings = Some(Box::new(Provider { fail: false }));
        {
            let client = service.store.client.lock().await;
            client.batch_execute("CREATE FUNCTION mimir_test_reject_belief_vector() RETURNS trigger LANGUAGE plpgsql AS $$ BEGIN RAISE EXCEPTION 'fixture vector publication rejected'; END $$; CREATE TRIGGER mimir_test_reject_belief_vector BEFORE INSERT ON belief_embeddings FOR EACH STATEMENT EXECUTE FUNCTION mimir_test_reject_belief_vector()").await.unwrap();
        }
        let failed = service
            .publish_supported_belief(draft(), None, source.id)
            .await;
        {
            let client = service.store.client.lock().await;
            client.batch_execute("DROP TRIGGER mimir_test_reject_belief_vector ON belief_embeddings; DROP FUNCTION mimir_test_reject_belief_vector()").await.unwrap();
        }
        assert!(failed.is_err());
        assert!(!service
            .store
            .list_beliefs()
            .await
            .unwrap()
            .iter()
            .any(|belief| belief.project.as_deref() == Some(project.as_str())));

        let published = service
            .publish_supported_belief(draft(), None, source.id)
            .await
            .unwrap();
        let stored = service
            .store
            .get_belief(published.id)
            .await
            .unwrap()
            .unwrap();
        assert_eq!(stored.probability.value(), 0.6);
        assert_eq!(stored.confidence.value(), 0.3);
        assert_eq!(
            service
                .store
                .get_evidence_for_beliefs(&[published.id])
                .await
                .unwrap(),
            vec![(published.id, source.id, 0.0)]
        );
        let client = service.store.client.lock().await;
        let vectors: i64 = client
            .query_one(
                "SELECT count(*) FROM belief_embeddings WHERE belief_id=$1",
                &[&published.id],
            )
            .await
            .unwrap()
            .get(0);
        assert_eq!(vectors, 1);
        drop(client);
        // Review-created beliefs obey the same prepare-then-publish rule.
        let experience: crate::learning::Experience = serde_json::from_value(serde_json::json!({
            "id":Uuid::new_v4(), "project":project, "context":"backup retention",
            "action":"check retention documentation", "outcome":"success", "evidence":["document read"], "pattern_id":null
        }))
        .unwrap();
        let experience = service
            .create_experience(&experience.clone().with_identity(()))
            .await
            .unwrap()
            .experience;
        let mut review: crate::learning::Review = serde_json::from_value(serde_json::json!({
            "experience_id":experience.id, "experience_revision":1, "reviewer":"fixture",
            "rationale":"document confirms retention", "candidates":[{
                "kind":"belief", "key":"retention", "content":"Backups are kept for 30 days.",
                "supporting_passage_id":source.id
            }]
        }))
        .unwrap();
        service.embeddings = Some(Box::new(Provider { fail: true }));
        let mut stale = review.clone();
        stale.experience_revision += 1;
        let stale_source = service
            .review_supported_experience(&stale, 0)
            .await
            .unwrap_err();
        let stale_review = service
            .review_supported_experience(&review, 1)
            .await
            .unwrap_err();
        for (error, path) in [
            (
                stale_source,
                serde_json::json!(["review", "experience_revision"]),
            ),
            (
                stale_review,
                serde_json::json!(["expected_review_revision"]),
            ),
        ] {
            let refusal = error.downcast_ref::<crate::validation::Refusal>().unwrap();
            assert_eq!(refusal.fault.code, crate::validation::Code::StaleRevision);
            assert_eq!(serde_json::to_value(&refusal.fault.path).unwrap(), path);
        }
        assert!(format!(
            "{:#}",
            service
                .review_supported_experience(&review, 0)
                .await
                .unwrap_err()
        )
        .contains("fixture embedding failed"));
        assert!(service
            .store
            .existing_belief_candidates(experience.id)
            .await
            .unwrap()
            .is_empty());
        assert_eq!(
            service
                .get_experience(experience.id)
                .await
                .unwrap()
                .unwrap()
                .review_revision,
            0
        );
        service.embeddings = Some(Box::new(Provider { fail: false }));
        if let crate::learning::Candidate::Belief {
            supporting_passage_id,
            ..
        } = &mut review.candidates[0]
        {
            *supporting_passage_id = None;
        }
        assert!(service
            .review_supported_experience(&review, 0)
            .await
            .is_err());
        if let crate::learning::Candidate::Belief {
            supporting_passage_id,
            ..
        } = &mut review.candidates[0]
        {
            *supporting_passage_id = Some(source.id);
        }
        let applied = service
            .review_supported_experience(&review, 0)
            .await
            .unwrap();
        let candidate_id = applied.candidate_ids["retention"];
        assert_eq!(
            service
                .store
                .get_evidence_for_beliefs(&[candidate_id])
                .await
                .unwrap(),
            vec![(candidate_id, source.id, 0.0)]
        );
        // A completed retry uses the existing belief without invoking a provider.
        service.embeddings = Some(Box::new(Provider { fail: true }));
        let retried = service
            .review_supported_experience(&review, 0)
            .await
            .unwrap();
        assert_eq!(retried.candidate_ids, applied.candidate_ids);
        service.delete_project(&project).await.unwrap();
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn grounding_edits_only_recalculate_changed_evidence_and_rollback_on_error() {
        let cfg = isolation::fixture().database_config();
        crate::db::migrate(&cfg).await.unwrap();
        let store =
            AgeStore::new(crate::db::connect(&cfg).await.unwrap(), cfg.dbname.clone()).unwrap();
        let project = format!("grounding-{}", Uuid::new_v4());
        let target =
            Belief::new_in_project("grounding target".into(), 0.5, 0.0, project.clone()).unwrap();
        let dependent =
            Belief::new_in_project("grounding dependent".into(), 0.5, 0.0, project.clone())
                .unwrap();
        let passage = DocumentChunk::new(
            format!("/fixture/{project}.md"),
            vec![],
            "An observed receipt.".into(),
            None,
            Some(project),
        );
        let target = store.insert_belief(&target).await.unwrap();
        let dependent = store.insert_belief(&dependent).await.unwrap();
        let passage = store.insert_document_chunk(&passage).await.unwrap();
        let links = || async { store.get_evidence_for_beliefs(&[target.id]).await.unwrap() };
        let target_value = || async {
            store
                .get_belief(target.id)
                .await
                .unwrap()
                .unwrap()
                .probability
        };
        let dependent_value = || async {
            store
                .get_belief(dependent.id)
                .await
                .unwrap()
                .unwrap()
                .probability
        };
        let add = |weight| {
            store.insert_evidence(passage.id, target.id, Probability::new(weight).unwrap())
        };
        let remove = || store.delete_evidence(passage.id, target.id);

        // A posterior different from the fixed prior makes needless recalculation visible.
        store.update_belief_beta(target.id, 9.0, 1.0).await.unwrap();
        let before = target_value().await;
        assert_ne!(before, target.probability);
        add(0.0).await.unwrap();
        assert_eq!(links().await, vec![(target.id, passage.id, 0.0)]);
        assert_eq!(target_value().await, before);
        remove().await.unwrap();
        remove().await.unwrap();
        assert!(links().await.is_empty());
        assert_eq!(target_value().await, before);

        store
            .update_belief_beta(target.id, target.alpha0, target.beta0)
            .await
            .unwrap();
        store
            .insert_edge_and_propagate(
                &Edge::new(target.id, dependent.id, EdgeType::Supports, 1.0).unwrap(),
            )
            .await
            .unwrap();
        let dependent_before = dependent_value().await;
        add(0.5).await.unwrap();
        add(0.5).await.unwrap();
        let weighted = links().await;
        assert_eq!(weighted, vec![(target.id, passage.id, 0.5); 2]);
        let with_evidence = target_value().await;
        let dependent_with_evidence = dependent_value().await;
        assert!(with_evidence.value() > target.probability.value());
        assert!(dependent_with_evidence.value() > dependent_before.value());

        // Inject an invalid stored weight so recalculation rejects the edit.
        let graph = &store.graph_name;
        let target_id = target.id;
        let dependent_id = dependent.id;
        let bad_link =
            format!("MATCH (a:Belief {{id:'{dependent_id}'}}), (b:Belief {{id:'{target_id}'}})");
        let edit_bad_link = |edit: &str| {
            let sql = format!("SELECT * FROM ag_catalog.cypher('{graph}', $$ {bad_link} {edit} RETURN 1 $$) AS (ok ag_catalog.agtype)");
            let store = &store;
            async move { store.client.lock().await.query(&sql, &[]).await.unwrap() }
        };
        edit_bad_link("CREATE (a)-[:SUPPORTS {weight:2.0}]->(b)").await;
        for error in [add(0.5).await.unwrap_err(), remove().await.unwrap_err()] {
            assert_eq!(error.to_string(), "probability 2 is outside [0, 1]");
            assert_eq!(links().await, weighted);
            assert_eq!(target_value().await, with_evidence);
            assert_eq!(dependent_value().await, dependent_with_evidence);
        }
        edit_bad_link("MATCH (a)-[r:SUPPORTS]->(b) DELETE r").await;
        remove().await.unwrap();
        assert!(links().await.is_empty());
        assert_eq!(target_value().await, target.probability);
        assert_eq!(dependent_value().await, dependent_before);
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn project_deletion_rolls_back_before_a_fresh_retry() {
        let cfg = isolation::fixture().database_config();
        crate::db::migrate(&cfg).await.unwrap();
        let store =
            AgeStore::new(crate::db::connect(&cfg).await.unwrap(), cfg.dbname.clone()).unwrap();
        let project = format!("deletion-rollback-{}", Uuid::new_v4());
        let belief = Belief::new_in_project(
            "deletion rollback fixture".into(),
            0.5,
            0.0,
            project.clone(),
        )
        .unwrap();
        let belief = store.insert_belief(&belief).await.unwrap();
        store
            .insert_belief_embedding(belief.id, &[1.0, 0.0])
            .await
            .unwrap();
        let survivor = Belief::new_in_project(
            "surviving belief grounded in the deleted project".into(),
            0.5,
            0.0,
            format!("{project}-survivor"),
        )
        .unwrap();
        let survivor = store.insert_belief(&survivor).await.unwrap();
        let linked = Belief::new_in_project(
            "surviving belief supported by a deleted belief".into(),
            0.5,
            0.0,
            format!("{project}-survivor"),
        )
        .unwrap();
        let linked = store.insert_belief(&linked).await.unwrap();
        let unrelated = Belief::new_in_project(
            "unrelated surviving belief".into(),
            0.8,
            0.0,
            format!("{project}-survivor"),
        )
        .unwrap();
        let unrelated = store.insert_belief(&unrelated).await.unwrap();
        let edge = Edge::new(belief.id, linked.id, EdgeType::Supports, 1.0).unwrap();
        store.insert_edge_and_propagate(&edge).await.unwrap();
        let with_support = store.get_belief(linked.id).await.unwrap().unwrap();
        assert!(with_support.probability.value() > linked.probability.value());
        let path = format!("/fixture/{project}.md");
        let passage = DocumentChunk::new(
            path.clone(),
            vec![],
            "This passage supports the surviving belief.".into(),
            None,
            Some(project.clone()),
        );
        let passage = store
            .replace_document(&path, std::slice::from_ref(&passage), &[vec![1.0, 0.0]])
            .await
            .unwrap()
            .remove(0);
        store
            .insert_evidence(passage.id, survivor.id, Probability::new(1.0).unwrap())
            .await
            .unwrap();
        let with_evidence = store.get_belief(survivor.id).await.unwrap().unwrap();
        assert!(with_evidence.probability.value() > survivor.probability.value());
        let experience = crate::learning::NewExperience {
            id: (),
            project: project.clone(),
            context: "deletion rollback".into(),
            action: "verify evidence".into(),
            outcome: crate::learning::Outcome::Unknown,
            evidence: vec!["isolated fixture".into()],
            belief_ids: vec![],
            pattern_id: None,
            proposal: None,
            learning_items: vec![],
        };
        store.create_experience(&experience).await.unwrap();
        let vectors_exist = || async {
            let client = store.client.lock().await;
            let row = client
                .query_one(
                    "SELECT EXISTS (SELECT 1 FROM belief_embeddings WHERE belief_id = $1), \
                 EXISTS (SELECT 1 FROM chunk_embeddings WHERE chunk_id = $2)",
                    &[&belief.id, &passage.id],
                )
                .await
                .unwrap();
            (row.get::<_, bool>(0), row.get::<_, bool>(1))
        };
        // Reject the commit after both deletion and recalculation ran.
        {
            let client = store.client.lock().await;
            client.batch_execute("CREATE FUNCTION mimir_test_reject_delete() RETURNS trigger LANGUAGE plpgsql AS $$ BEGIN RAISE EXCEPTION 'fixture deletion rejected'; END $$; CREATE CONSTRAINT TRIGGER mimir_test_reject_delete AFTER DELETE ON mimir_experiences DEFERRABLE INITIALLY DEFERRED FOR EACH ROW EXECUTE FUNCTION mimir_test_reject_delete()").await.unwrap();
        }
        let failed = store.delete_project_complete(&project).await;
        {
            let client = store.client.lock().await;
            client.batch_execute("DROP TRIGGER mimir_test_reject_delete ON mimir_experiences; DROP FUNCTION mimir_test_reject_delete()").await.unwrap();
        }
        let error = failed.unwrap_err();
        assert!(error.chain().any(|cause| cause
            .downcast_ref::<tokio_postgres::Error>()
            .and_then(tokio_postgres::Error::as_db_error)
            .is_some_and(|detail| detail.message() == "fixture deletion rejected")));
        assert!(store.get_belief(belief.id).await.unwrap().is_some());
        assert!(store.get_chunk_by_id(passage.id).await.unwrap().is_some());
        assert_eq!(vectors_exist().await, (true, true));
        assert_eq!(
            store
                .get_belief(survivor.id)
                .await
                .unwrap()
                .unwrap()
                .probability,
            with_evidence.probability
        );
        assert_eq!(
            store
                .get_belief(linked.id)
                .await
                .unwrap()
                .unwrap()
                .probability,
            with_support.probability
        );
        assert_eq!(
            store.delete_project_complete(&project).await.unwrap(),
            (1, 1)
        );
        assert!(store.get_belief(belief.id).await.unwrap().is_none());
        assert!(store.get_chunk_by_id(passage.id).await.unwrap().is_none());
        assert_eq!(vectors_exist().await, (false, false));
        assert_eq!(
            store
                .get_belief(survivor.id)
                .await
                .unwrap()
                .unwrap()
                .probability,
            survivor.probability
        );
        assert_eq!(
            store
                .get_belief(linked.id)
                .await
                .unwrap()
                .unwrap()
                .probability,
            linked.probability
        );
        assert_eq!(
            store
                .get_belief(unrelated.id)
                .await
                .unwrap()
                .unwrap()
                .probability,
            unrelated.probability
        );
        assert_eq!(
            store.delete_project_complete(&project).await.unwrap(),
            (0, 0)
        );
    }

    #[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
    #[tokio::test]
    async fn candidate_allocation_rejects_live_and_retired_occupied_ids() {
        let cfg = isolation::fixture().database_config();
        let dbname = cfg.dbname.clone();
        crate::db::migrate(&cfg).await.unwrap();
        let store = AgeStore::new(crate::db::connect(&cfg).await.unwrap(), dbname).unwrap();
        let project = format!("identity-fixture-{}", Uuid::new_v4());
        let live = Belief::new_in_project(
            "identity collision fixture".into(),
            0.5,
            0.0,
            project.clone(),
        )
        .unwrap();
        let live = store.insert_belief(&live).await.unwrap();
        let mut client = store.client.lock().await;
        client
            .batch_execute("SET default_transaction_isolation TO 'repeatable read'")
            .await
            .unwrap();
        let tx = learning_transaction(&mut client).await.unwrap();
        let isolation: String = tx
            .query_one("SHOW transaction_isolation", &[])
            .await
            .unwrap()
            .get(0);
        assert_eq!(isolation, "read committed");
        tx.query("SELECT pg_advisory_xact_lock(671942183)", &[])
            .await
            .unwrap();
        assert!(store
            .ensure_candidate_identity_free(&tx, Uuid::new_v4())
            .await
            .is_ok());
        assert!(store
            .ensure_candidate_identity_free(&tx, live.id)
            .await
            .is_err());
        let experience = Uuid::new_v4();
        let retired = Uuid::new_v4();
        tx.execute(
            "INSERT INTO mimir_experiences(id,project,revision) VALUES($1,'fixture',1)",
            &[&experience],
        )
        .await
        .unwrap();
        tx.execute("INSERT INTO mimir_review_candidates(experience_id,candidate_key,kind,node_id,declaration,retired) VALUES($1,'retired','belief',$2,'{}'::jsonb,true)", &[&experience,&retired]).await.unwrap();
        assert!(store
            .ensure_candidate_identity_free(&tx, retired)
            .await
            .is_err());
        tx.rollback().await.unwrap();
        drop(client);
        store.delete_project(&project).await.unwrap();
    }
}
