//! Correction dialogue for missing graph references (312) and stale review
//! revisions (94): a refused review explains the repair and commits nothing;
//! the same MCP connection accepts the corrected request afterwards.
#[allow(dead_code)]
#[allow(clippy::duplicate_mod)]
#[path = "../../../tests/support/isolation.rs"]
mod isolation;
use isolation::SeedLegacyBeliefs;

use super::handle_tool_call;
use anyhow::{ensure, Result};
use mimir_core::{config::Config, graph::MemoryType, MimirService};
use serde_json::{json, Value};
use uuid::Uuid;

fn experience(project: &str) -> Value {
    json!({"project":project,"problem":"stale layout","conditions":["desktop"],"decision":"observe","reasoning":"verify change","expectation":"updated indicator","observation":"indicator updated","outcome":"success","lesson":"check indicator","applicability":"desktop","evidence":[{"type":"verification","property":"layout","method":"read indicator","expected":"updated","actual":"updated"}]})
}

fn review(experience_id: Uuid, expected_review_revision: i64, feedback: Value) -> Value {
    json!({"review":{"experience_id":experience_id,"experience_revision":1,"reviewer":"correction-fixture","rationale":"verify correction dialogue","decision":"confirm","evidence_index":0,"feedback":feedback},"expected_review_revision":expected_review_revision})
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn stale_experience_correction_preserves_history_and_accepts_rebased_change() -> Result<()> {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let fixture = isolation::fixture();
    let service = MimirService::connect(&Config {
        database: fixture.database_config(),
        embeddings: None,
        llm: None,
        judge: None,
        email: None,
        retirement: None,
    })
    .await?;
    let project = format!("experience-correction-{}", Uuid::new_v4());
    let saved = handle_tool_call(
        &service,
        "record_experience",
        &json!({"experience": experience(&project), "expected_revision": 0}),
    )
    .await?;
    ensure!(saved["revision"] == 1);
    let id: Uuid = serde_json::from_value(saved["experience"]["id"].clone())?;
    let mut first_correction = experience(&project);
    first_correction["id"] = json!(id);
    first_correction["decision"] = json!("inspect the running process");
    let args = json!({"experience": first_correction, "expected_revision": 1});
    let current = handle_tool_call(&service, "record_experience", &args).await?;
    ensure!(current["experience"]["id"] == json!(id));
    ensure!(current["revision"] == 2);
    ensure!(handle_tool_call(&service, "record_experience", &args).await? == current);
    let history = service.experience_history(id).await?;
    ensure!(history["experiences"].as_array().map(Vec::len) == Some(1));

    let mut changed = experience(&project);
    changed["id"] = json!(id);
    changed["problem"] = json!("corrected observation context");
    let mut malformed = changed.clone();
    malformed["outcome"] = json!("maybe");
    let mut rebased = first_correction.clone();
    rebased["problem"] = changed["problem"].clone();
    let mut child = Command::new(&fixture.mcp)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    {
        let mut input = child.stdin.take().unwrap();
        for (req, tool, args) in [
            (
                "stale",
                "record_experience",
                json!({"experience": changed, "expected_revision": 1}),
            ),
            (
                "malformed",
                "record_experience",
                json!({"experience": false, "expected_revision": 2}),
            ),
            (
                "malformed_outcome",
                "record_experience",
                json!({"experience": malformed, "expected_revision": 2}),
            ),
            (
                "out_of_range",
                "record_experience",
                json!({"experience": rebased, "expected_revision": i64::MAX as u64 + 1}),
            ),
            ("snapshot", "get_experience", json!({"id": id})),
            ("history", "experience_history", json!({"id": id})),
            (
                "corrected",
                "record_experience",
                json!({"experience": rebased, "expected_revision": 2}),
            ),
        ] {
            writeln!(
                input,
                "{}",
                json!({"jsonrpc":"2.0", "id":req, "method":"tools/call",
                "params":{"name":tool, "arguments":args}})
            )?;
        }
    }
    let output = child.wait_with_output()?;
    ensure!(
        output.status.success(),
        "MCP process failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let replies = std::str::from_utf8(&output.stdout)?
        .lines()
        .map(serde_json::from_str::<Value>)
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let reply = |id: &str| -> Result<Value> {
        let text = replies
            .iter()
            .find(|reply| reply["id"] == id)
            .and_then(|reply| reply["result"]["content"][0]["text"].as_str())
            .ok_or_else(|| anyhow::anyhow!("missing {id} reply: {replies:?}"))?;
        Ok(serde_json::from_str(text)?)
    };
    let refused = reply("stale")?;
    ensure!(refused["status"] == "needs_correction");
    ensure!(refused["path"] == json!(["expected_revision"]));
    ensure!(refused["fault"]["code"] == "stale_revision");
    ensure!(refused["reason"]
        .as_str()
        .is_some_and(|text| text.contains("get_experience")));
    let malformed = reply("malformed")?;
    ensure!(malformed["status"] == "needs_correction");
    ensure!(malformed["path"] == json!(["experience"]));
    ensure!(malformed["fault"]["code"] == "malformed_input");
    let outcome = reply("malformed_outcome")?;
    ensure!(outcome["status"] == "needs_correction");
    ensure!(outcome["path"] == json!(["experience", "outcome"]));
    ensure!(outcome["fault"]["code"] == "malformed_input");
    let out_of_range = reply("out_of_range")?;
    ensure!(out_of_range["status"] == "needs_correction");
    ensure!(out_of_range["path"] == json!(["expected_revision"]));
    ensure!(reply("snapshot")? == current);
    ensure!(reply("history")? == history);
    let corrected = reply("corrected")?;
    ensure!(corrected["revision"] == 3);
    ensure!(corrected["experience"]["proposal"]["problem"] == rebased["problem"]);
    Ok(())
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[test]
fn document_search_unavailability_and_invalid_context_are_actionable_mcp_replies() -> Result<()> {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let fixture = isolation::fixture();
    let mut child = Command::new(&fixture.mcp)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    {
        let mut input = child.stdin.take().unwrap();
        for (id, context) in [("search", "find backups"), ("blank", " \n ")] {
            writeln!(
                input,
                "{}",
                json!({"jsonrpc":"2.0","id":id,"method":"tools/call",
                "params":{"name":"query_document","arguments":{"context":context}}})
            )?;
        }
        writeln!(
            input,
            "{}",
            json!({"jsonrpc":"2.0","id":"catalogue","method":"tools/list"})
        )?;
    }
    let output = child.wait_with_output()?;
    ensure!(
        output.status.success(),
        "MCP server failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let replies = std::str::from_utf8(&output.stdout)?
        .lines()
        .map(serde_json::from_str::<Value>)
        .collect::<std::result::Result<Vec<_>, _>>()?;
    ensure!(
        replies.len() == 3,
        "expected three replies, received {replies:?}"
    );
    let tool_reply = |index: usize| {
        serde_json::from_str::<Value>(
            replies[index]["result"]["content"][0]["text"]
                .as_str()
                .unwrap(),
        )
    };
    let unavailable = tool_reply(0)?;
    assert_eq!(unavailable["status"], "needs_input");
    assert!(unavailable["reason"]
        .as_str()
        .unwrap()
        .contains("no embedding provider is configured"));
    assert!(unavailable["reason"].as_str().unwrap().contains("retry"));
    let correction = tool_reply(1)?;
    assert_eq!(correction["status"], "needs_correction");
    assert_eq!(correction["path"], json!(["context"]));
    assert!(replies[2]["result"]["tools"].is_array());
    Ok(())
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn missing_references_and_stale_revisions_are_correctable() -> Result<()> {
    let service = MimirService::connect(&Config {
        database: isolation::fixture().database_config(),
        embeddings: None,
        llm: None,
        judge: None,
        email: None,
        retirement: None,
    })
    .await?;
    let project = format!("corrections-{}", Uuid::new_v4());
    let saved = handle_tool_call(
        &service,
        "record_experience",
        &json!({"experience":experience(&project),"expected_revision":0}),
    )
    .await?;
    let experience_id: Uuid = serde_json::from_value(saved["experience"]["id"].clone())?;
    let belief = service
        .seed_legacy_belief_in_project(
            "correction fixture belief",
            0.8,
            0.8,
            &project,
            MemoryType::Fact,
        )
        .await?;

    // 312: a review referencing a belief that does not exist is refused with
    // the repair path, commits nothing, and the same connection stays usable.
    let missing = super::judge_call(
        &service,
        &review(
            experience_id,
            0,
            json!([{"belief_id":Uuid::new_v4(),"verdict":"support","weight":0.5}]),
        ),
    )
    .await;
    let refusal = missing.expect_err("missing belief reference must be refused");
    let message = refusal.to_string();
    ensure!(
        message.contains("was not found"),
        "missing-reference refusal must name the problem: {message}"
    );
    ensure!(
        message.contains("resubmit"),
        "missing-reference refusal must offer a repair path: {message}"
    );
    ensure!(
        handle_tool_call(
            &service,
            "get_learning_review",
            &json!({"id":experience_id})
        )
        .await?["review"]
            .is_null(),
        "a refused review must commit nothing"
    );

    // The corrected review (existing belief) succeeds on the same connection.
    let corrected = super::judge_call(
        &service,
        &review(
            experience_id,
            0,
            json!([{"belief_id":belief.id,"verdict":"support","weight":0.5}]),
        ),
    )
    .await?;
    ensure!(
        corrected["review_revision"] == 1,
        "corrected review must publish: {corrected}"
    );

    // 94: reusing the old expected review revision is stale and explained;
    // reading the current revision and resubmitting succeeds.
    let stale = super::judge_call(
        &service,
        &review(
            experience_id,
            0,
            json!([{"belief_id":belief.id,"verdict":"support","weight":0.6}]),
        ),
    )
    .await;
    let stale_error = stale.expect_err("stale review revision must be refused");
    let refusal = stale_error
        .downcast_ref::<mimir_core::validation::Refusal>()
        .expect("stale review should have a structured correction");
    assert_eq!(
        refusal.fault.code,
        mimir_core::validation::Code::StaleRevision
    );
    assert_eq!(
        serde_json::to_value(&refusal.fault.path)?,
        json!(["expected_review_revision"])
    );
    let stale_message = stale_error.to_string();
    ensure!(
        stale_message.to_lowercase().contains("stale"),
        "stale revision refusal must say so: {stale_message}"
    );
    ensure!(
        stale_message.contains("current is 1"),
        "stale revision refusal must name the current revision: {stale_message}"
    );
    let mut change = experience(&project);
    change["id"] = json!(experience_id);
    change["observation"] = json!("corrected observation");
    handle_tool_call(
        &service,
        "record_experience",
        &json!({"experience":change,"expected_revision":1}),
    )
    .await?;
    let mut vote = review(
        experience_id,
        1,
        json!([{"belief_id":belief.id,"verdict":"support","weight":0.6}]),
    );
    vote["review"]["experience_revision"] = json!(2);
    let retried = super::judge_call(&service, &vote).await?;
    ensure!(retried["review_revision"] == 2);
    let malformed = json!({"project":project,"context":"key validation","action":"observe","outcome":"unknown","evidence":["I suggest checking twice."],
        "learning_items":[{"key":" padded-key ","kind":"suggestion","actor":"agent","statement":"I suggest checking twice.","conditions":"untried"}]});
    let refused = handle_tool_call(
        &service,
        "record_experience",
        &json!({"experience":malformed,"expected_revision":0}),
    )
    .await;
    let key_error = refused.expect_err("malformed local key must be refused");
    ensure!(
        key_error.to_string().contains("Unknown field"),
        "malformed key refusal must name the repair: {key_error}"
    );
    ensure!(
        service
            .select_pending_experiences(Some(&project), None, &[])
            .await?
            .is_empty(),
        "a refused experience must not be stored"
    );
    Ok(())
}

#[test]
fn quotations_and_undeclared_candidate_references_cannot_enter_decisions() {
    for field in ["extracted_items", "candidate_feedback", "assessments"] {
        let mut args = review(Uuid::new_v4(), 0, json!([]));
        args["review"][field] = json!([{"candidate_key":"undeclared","statement":"fabricated"}]);
        let err = super::admit_tool_arguments("review_experience", &args).unwrap_err();
        ensure_path(&err, field);
    }
}
fn ensure_path(err: &anyhow::Error, field: &str) {
    let refusal = err
        .downcast_ref::<mimir_core::validation::Refusal>()
        .unwrap();
    assert_eq!(
        serde_json::to_value(&refusal.fault.path).unwrap(),
        json!(["review", field])
    );
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn review_history_stays_readable_after_candidate_deletion() -> Result<()> {
    struct Provider;
    impl mimir_core::embed::EmbeddingProvider for Provider {
        fn embed<'a>(&'a self, texts: &'a [String]) -> mimir_core::embed::EmbedFuture<'a> {
            Box::pin(async move { Ok(vec![vec![1.0, 0.0]; texts.len()]) })
        }
    }
    let service = MimirService::connect(&Config {
        database: isolation::fixture().database_config(),
        embeddings: None,
        llm: None,
        judge: None,
        email: None,
        retirement: None,
    })
    .await?
    .with_embedding_provider(Box::new(Provider));

    let project = format!("history-{}", Uuid::new_v4());
    let document = std::env::temp_dir().join(format!("mimir-315-{}.md", Uuid::new_v4()));
    std::fs::write(&document, "# Fixture\n\nthe supporting passage text\n")?;
    service
        .load_document(&document.to_string_lossy(), Some(&project))
        .await?;
    let passage = service
        .query_document("supporting passage", Some(&project), Some(1))
        .await?;
    ensure!(!passage.is_empty(), "fixture passage must be indexed");
    let passage_id = Uuid::parse_str(&passage[0].id)?;

    let saved = handle_tool_call(
        &service,
        "record_experience",
        &json!({"experience":experience(&project),"expected_revision":0}),
    )
    .await?;
    let experience_id: Uuid = serde_json::from_value(saved["experience"]["id"].clone())?;
    let supported = json!({"review":{"experience_id":experience_id,"experience_revision":1,"reviewer":"history-fixture","rationale":"publish one candidate",
            "decision":"accept","evidence_index":0,
            "candidates":[{"kind":"belief","key":"history-candidate","content":"A stored lesson","memory_type":"Fact","supporting_passage_id":passage_id}]},"expected_review_revision":0});
    let mut unsupported = supported.clone();
    unsupported["review"]["candidates"][0]
        .as_object_mut()
        .unwrap()
        .remove("supporting_passage_id");
    let before = service.experience_history(experience_id).await?;
    let refusal = super::judge_call(&service, &unsupported)
        .await
        .unwrap_err()
        .downcast::<mimir_core::validation::Refusal>()?;
    use mimir_core::validation::{Code, Segment};
    ensure!(refusal.fault.code == Code::MissingEvidence);
    ensure!(
        refusal.fault.path
            == [
                Segment::Key("review".into()),
                Segment::Key("candidates".into()),
                Segment::Index(0),
                Segment::Key("supporting_passage_id".into())
            ]
    );
    ensure!(service.experience_history(experience_id).await? == before);
    let reviewed = super::judge_call(&service, &supported).await?;
    let candidate_id = Uuid::parse_str(
        reviewed["candidate_ids"]["history-candidate"]
            .as_str()
            .unwrap_or_default(),
    )?;

    ensure!(
        service.delete_belief(candidate_id).await?,
        "fixture candidate must be deletable"
    );
    ensure!(
        !handle_tool_call(
            &service,
            "get_learning_review",
            &json!({"id":experience_id})
        )
        .await?["review"]
            .is_null(),
        "the completed review must stay readable after candidate deletion"
    );
    let history =
        handle_tool_call(&service, "experience_history", &json!({"id":experience_id})).await?;
    ensure!(
        history["reviews"]
            .as_array()
            .is_some_and(|rs| !rs.is_empty()),
        "review history must stay readable after candidate deletion: {history}"
    );
    Ok(())
}

/// 317/318: corrections cannot move an experience to another project, drop
/// or re-extract an already-recorded original item;
/// each refusal names the valid repair.
#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn protected_originals_are_explained_on_correction() -> Result<()> {
    let service = MimirService::connect(&Config {
        database: isolation::fixture().database_config(),
        embeddings: None,
        llm: None,
        judge: None,
        email: None,
        retirement: None,
    })
    .await?;
    let project = format!("protected-{}", Uuid::new_v4());
    let saved = handle_tool_call(
        &service,
        "record_experience",
        &json!({"experience":experience(&project),"expected_revision":0}),
    )
    .await?;
    let id = saved["experience"]["id"].clone();
    let mut change = experience("another-project");
    change["id"] = id.clone();
    let error = handle_tool_call(
        &service,
        "record_experience",
        &json!({"experience":change,"expected_revision":1}),
    )
    .await
    .unwrap_err();
    ensure!(error.to_string().contains("project is immutable"));
    ensure!(handle_tool_call(&service, "get_experience", &json!({"id":id})).await? == saved);
    Ok(())
}
