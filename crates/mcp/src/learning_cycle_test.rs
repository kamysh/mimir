//! Rust replacement for the old Python MCP learning-cycle check.
//! Uses the real MCP tool dispatcher and a disposable AGE database.
#[allow(dead_code)] // Shared guard exposes helpers for several test targets.
#[path = "../../../tests/support/isolation.rs"]
mod isolation;

use super::{handle_tool_call, tools_list};
use anyhow::{ensure, Result};
use mimir_core::{config::Config, MimirService};
use serde_json::json;
use uuid::Uuid;

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn candidate_review_retry_and_retrieval_through_mcp_tools() -> Result<()> {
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
    let capabilities = handle_tool_call(&service, "learning_capabilities", &json!({})).await?;
    ensure!(
        capabilities["item_accounting"] == true,
        "missing source contract"
    );
    ensure!(
        capabilities["contract_version"] == 5,
        "structured learning missing"
    );
    let old = json!({"project":"old","context":"free text","action":"inspect","outcome":"unknown","evidence":["empty"]});
    ensure!(handle_tool_call(
        &service,
        "record_experience",
        &json!({"expected_revision":0,"experience":old})
    )
    .await
    .is_err());
    let tools = tools_list();
    for required in [
        "record_experience",
        "review_experience",
        "pending_experiences",
        "query_learning_context",
    ] {
        ensure!(
            tools
                .as_array()
                .unwrap()
                .iter()
                .any(|t| t["name"] == required),
            "learning tool is missing"
        );
    }
    ensure!(
        tools.as_array().unwrap().iter().any(|tool| {
            tool["name"] == "insert_belief"
                && tool["inputSchema"]["required"]
                    .as_array()
                    .is_some_and(|keys| keys.iter().any(|key| key == "provenance"))
        }),
        "insert_belief schema omits provenance"
    );
    let project = format!("mcp-learning-{}", Uuid::new_v4());
    let passage = mimir_core::documents::DocumentChunk::new(
        format!("/fixture/{project}.md"),
        vec![],
        "Restart stale keyboard layout process after checking configuration".into(),
        None,
        Some(project.clone()),
    );
    let fixture_db = isolation::fixture().database_config();
    let store = mimir_core::store::AgeStore::new(
        mimir_core::db::connect(&fixture_db).await?,
        fixture_db.dbname.clone(),
    )?;
    let passage = store
        .replace_document(
            &passage.document_path,
            std::slice::from_ref(&passage),
            &[vec![1.0, 0.0]],
        )
        .await?
        .remove(0);
    let foreign_project = format!("{project}-foreign");
    let foreign_passage = mimir_core::documents::DocumentChunk::new(
        format!("/fixture/{foreign_project}.md"),
        vec![],
        passage.content.clone(),
        None,
        Some(foreign_project.clone()),
    );
    let foreign_passage = store
        .replace_document(
            &foreign_passage.document_path,
            std::slice::from_ref(&foreign_passage),
            &[vec![1.0, 0.0]],
        )
        .await?
        .remove(0);
    let foreign = service
        .publish_supported_belief(
            mimir_core::graph::Belief::new_in_project(
                passage.content.clone(),
                0.5,
                0.1,
                foreign_project.clone(),
            )?
            .with_memory_type(mimir_core::graph::MemoryType::Fact),
            None,
            foreign_passage.id,
        )
        .await?;
    let result: Result<()> = async {
        let experience = json!({
            "project":project,"problem":"stale keyboard indicator","conditions":["layout changed"],"decision":"restart layout process","reasoning":"refresh state","expectation":"updated indicator","observation":"indicator updated","outcome":"success","lesson":"restart after checking configuration","applicability":"stale indicator","evidence":[{"type":"verification","property":"keyboard layout","method":"compare indicator","expected":"current","actual":"current"}]
        });
        let first = handle_tool_call(
            &service,
            "record_experience",
            &json!({"experience":experience,"expected_revision":0}),
        )
        .await?;
        ensure!(first["revision"] == 1, "source was not recorded");
        let id: Uuid = serde_json::from_value(first["experience"]["id"].clone())?;
        ensure!(
            handle_tool_call(
                &service,
                "pending_experiences",
                &json!({"project":project,"limit":1})
            )
            .await?[0]["experience"]["id"]
                == id.to_string(),
            "source was not pending"
        );
        let review = json!({
            "experience_id":id,"experience_revision":1,"reviewer":"rust-fixture",
            "rationale":"one observed incident, one owned candidate","decision":"accept","evidence_index":0,
            "candidates":[{"kind":"belief","key":"layout-lesson","content":"Restart stale keyboard layout process after checking configuration","memory_type":"Experiential","supporting_passage_id":passage.id}]
        });
        let mut wrong_project=review.clone();
        wrong_project.as_object_mut().unwrap().remove("candidates");
        wrong_project["decision"]=json!("confirm");
        wrong_project["feedback"]=json!([{"belief_id":foreign.id,"verdict":"support","weight":0.5}]);
        // A project read includes global beliefs seeded by other fixture tests.
        let before = handle_tool_call(&service,"list_beliefs",&json!({"project":project})).await?;
        ensure!(before.is_array(), "expected a full list before refusal");
        let refused = super::judge_call(&service, &json!({"review":wrong_project,"expected_review_revision":0}))
            .await.expect_err("a review changed another project's belief");
        let refusal = refused.downcast_ref::<mimir_core::validation::Refusal>().expect("wrong-project reference did not remain correctable input");
        ensure!(matches!(refusal.fault.code, mimir_core::validation::Code::WrongIdentity), "wrong-project reference lost its identity diagnostic");
        ensure!(refusal.fault.message.contains(&foreign.id.to_string()) && refusal.fault.message.contains(&project), "correction omitted the offending belief or expected project");
        ensure!(handle_tool_call(&service,"get_experience",&json!({"id":id})).await?["review_revision"] == 0, "rejected review was committed");
        ensure!(handle_tool_call(&service,"list_beliefs",&json!({"project":project})).await? == before, "refused review left a belief candidate behind");
        ensure!(handle_tool_call(&service,"list_patterns",&json!({"project":project})).await?.as_array().is_some_and(Vec::is_empty), "refused review left a pattern candidate behind");
        let applied = super::judge_call(&service,
            &json!({"review":review,"expected_review_revision":0}),
        )
        .await?;
        let belief_id = applied["candidate_ids"]["layout-lesson"].clone();

        ensure!(belief_id.is_string(), "candidate ID missing");
        let retry = super::judge_call(&service,
            &json!({"review":review,"expected_review_revision":0}),
        )
        .await?;
        ensure!(
            retry["candidate_ids"]["layout-lesson"] == belief_id,
            "retry created another candidate"
        );
        ensure!(
            handle_tool_call(&service, "pending_experiences", &json!({"project":project}))
                .await?
                .as_array()
                .is_some_and(Vec::is_empty),
            "source remained pending"
        );
        let explanation =
            handle_tool_call(&service, "explain_belief", &json!({"id":belief_id})).await?;
        ensure!(
            explanation["candidate_provenance"]["experience_id"] == id.to_string(),
            "candidate lost incident provenance"
        );
        let context = handle_tool_call(
            &service,
            "query_learning_context",
            &json!({"project":project,"context":"stale keyboard layout process","limit":20}),
        )
        .await?;
        ensure!(
            context["beliefs"]
                .as_array()
                .is_some_and(|beliefs| beliefs.iter().any(|b| b["id"] == belief_id)),
            "later retrieval missed the candidate"
        );
        for (decision,verdict) in [("confirm","support"),("contradict","defeat")]{
            let mut later=experience.clone();
            later["observation"]=json!(format!("Independent evidence for {decision}"));
            later["belief_ids"]=json!([belief_id]);
            let saved=handle_tool_call(&service,"record_experience",&json!({"expected_revision":0,"experience":later})).await?;
            let mut vote=wrong_project.clone();
            vote["experience_id"]=saved["experience"]["id"].clone();
            vote["decision"]=json!(decision);
            vote["feedback"]=json!([{"belief_id":belief_id,"verdict":verdict,"weight":0.5}]);
            let result=super::judge_call(&service,&json!({"review":vote,"expected_review_revision":0})).await?;
            ensure!(result["reviewed_revision"]==1);
        }
        let direct = json!({"content":"User requires a verification step", "probability":0.9,
            "confidence":0.5,"project":project});
        ensure!(
            handle_tool_call(&service, "insert_belief", &direct)
                .await
                .is_err(),
            "untagged direct belief was accepted"
        );
        let mut incident_labeled = direct.clone();
        incident_labeled["provenance"] = json!({"basis":"agent_report",
            "reference":"the queued incident"});
        ensure!(
            handle_tool_call(&service, "insert_belief", &incident_labeled)
                .await
                .is_err(),
            "incident report was accepted as independent provenance"
        );
        let mut independent = direct;
        independent["provenance"] = json!({"basis":"user_instruction",
            "reference":"fixture user requirement"});
        let missing_support = handle_tool_call(&service, "insert_belief", &independent)
            .await.expect_err("a belief without an indexed supporting passage was stored");
        ensure!(
            missing_support.downcast_ref::<mimir_core::validation::Refusal>()
                .is_some_and(|refusal| refusal.fault.path == vec![mimir_core::validation::Segment::Key("supporting_passage_id".into())]),
            "missing supporting passage did not explain the required correction"
        );
        independent["content"] = json!(passage.content);
        independent["supporting_passage_id"] = json!(passage.id);
        let published = handle_tool_call(&service, "insert_belief", &independent).await?;
        let stored = handle_tool_call(&service, "get_belief", &json!({"id":published["id"]})).await?;
        ensure!(stored["content"] == passage.content, "prepared direct belief was not published");
        Ok(())
    }
    .await;
    service.delete_project(&project).await?;
    service.delete_project(&foreign_project).await?;
    result
}
