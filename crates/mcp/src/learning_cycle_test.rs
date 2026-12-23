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

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn independent_uses_reinforce_the_original_procedure_once() -> Result<()> {
    let service = MimirService::connect(&Config {
        database: isolation::fixture().database_config(),
        embeddings: None,
        llm: None,
        judge: None,
        email: None,
        retirement: None,
    })
    .await?;
    let project = format!("reinforce-{}", Uuid::new_v4());
    let pattern = service
        .add_pattern_in_project(
            "stale daemon",
            "probe process counters",
            0.5,
            Some(&project),
        )
        .await?;
    let query = json!({"project":project, "context":"stale daemon"});
    let counts = async |success: u64, failure: u64| {
        let page = handle_tool_call(&service, "query_learning_context", &query).await?;
        let entries = page["patterns"].as_array().unwrap();
        let item = entries
            .iter()
            .find(|v| v["pattern"]["id"] == json!(pattern.id))
            .unwrap();
        assert_eq!(item["successes"], success);
        assert_eq!(item["failures"], failure);
        let all = service.list_patterns(Some(&project)).await?;
        assert_eq!(
            all.iter()
                .filter(|p| p.project.as_ref() == Some(&project))
                .map(|p| p.id)
                .collect::<Vec<_>>(),
            [pattern.id]
        );
        Ok::<_, anyhow::Error>(())
    };
    let mut proposal = json!({
        "project":project,"problem":"Which process serves this client?",
        "conditions":["shared daemon"],"decision":"probe process counters",
        "reasoning":"the version did not change","expectation":"one process responds",
        "observation":"one process responded","outcome":"success",
        "lesson":"check counters","applicability":"shared daemon",
        "evidence":[{"type":"verification","property":"responders","method":"request on client A","expected":"one","actual":"one"}],
        "pattern_id":pattern.id
    });
    let first = json!({"expected_revision":0,"experience":proposal});
    let saved = handle_tool_call(&service, "record_experience", &first).await?;
    let id = saved["experience"]["id"].clone();
    let mut args = json!({"expected_review_revision":0,"review":{
        "experience_id":id, "experience_revision":1,"reviewer":"fixture",
        "rationale":"one independent use of the recorded procedure","decision":"reinforce","evidence_index":0
    }});
    let mut copy = args.clone();
    copy["review"]["decision"] = json!("accept");
    copy["review"]["candidates"] = json!([{"kind":"pattern","key":"copy","situation":"stale daemon after restart","approach":"probe twice"}]);
    assert!(super::judge_call(&service, &copy).await.is_err());
    copy["review"]["decision"] = json!("reinforce");
    assert!(super::judge_call(&service, &copy).await.is_err());
    let mut invalid = args.clone();
    invalid["review"]["evidence_index"] = json!(1);
    assert!(super::judge_call(&service, &invalid).await.is_err());
    counts(0, 0).await?;
    for _ in 0..2 {
        let receipt = super::judge_call(&service, &args).await?;
        assert_eq!(receipt["reviewed_revision"], 1);
        assert_eq!(receipt["review_revision"], 1);
        assert_eq!(
            handle_tool_call(&service, "record_experience", &first).await?["experience"]["id"],
            id
        );
        counts(1, 0).await?;
    }
    let status = handle_tool_call(&service, "get_learning_review", &json!({"id":id})).await?;
    assert_eq!(status["review"]["decision"], "reinforce");
    assert_eq!(status["review"]["evidence_index"], 0);
    assert!(status["unresolved_items"].is_null());
    let mut second = first.clone();
    second["experience"]["evidence"][0]["method"] = json!("request on independent client B");
    let another = handle_tool_call(&service, "record_experience", &second).await?;
    let mut independent = args.clone();
    independent["review"]["experience_id"] = another["experience"]["id"].clone();
    assert_ne!(another["experience"]["id"], id);
    super::judge_call(&service, &independent).await?;
    counts(2, 0).await?;
    proposal["id"] = id.clone();
    proposal["outcome"] = json!("failure");
    proposal["observation"] = json!("two processes responded");
    proposal["evidence"][0]["actual"] = json!("two");
    handle_tool_call(
        &service,
        "record_experience",
        &json!({"expected_revision":1,"experience":proposal}),
    )
    .await?;
    counts(2, 0).await?;
    assert!(super::judge_call(&service, &args).await.is_err());
    args["review"]["experience_revision"] = json!(2);
    args["expected_review_revision"] = json!(1);
    super::judge_call(&service, &args).await?;
    counts(1, 1).await?;
    let history = handle_tool_call(&service, "experience_history", &json!({"id":id})).await?;
    assert_eq!(history["reviews"].as_array().unwrap().len(), 2);
    let mut unlinked = first.clone();
    unlinked["experience"]
        .as_object_mut()
        .unwrap()
        .remove("pattern_id");
    let missing = handle_tool_call(&service, "record_experience", &unlinked).await?;
    independent["review"]["experience_id"] = missing["experience"]["id"].clone();
    assert!(super::judge_call(&service, &independent).await.is_err());
    counts(1, 1).await?;
    service.delete_project(&project).await?;
    Ok(())
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn reinforcement_upgrade_preserves_reviews_and_rejects_empty_writes() -> Result<()> {
    let mut client = mimir_core::db::connect(&isolation::fixture().database_config()).await?;
    let tx = client.transaction().await?;
    // Restore the old check for new writes only. Other tests in this disposable
    // fixture may already have published valid 5.1 reviews.
    let old = include_str!("../../core/migrations/017_evidence_only.sql");
    let (_, check) = old
        .split_once("ADD CONSTRAINT mimir_requires_learning")
        .unwrap();
    tx.batch_execute(&format!(
        "ALTER TABLE public.mimir_review_versions DROP CONSTRAINT mimir_requires_learning,
         ADD CONSTRAINT mimir_requires_learning {} NOT VALID",
        check.trim().trim_end_matches(';')
    ))
    .await?;
    let id = Uuid::new_v4();
    tx.execute(
        "INSERT INTO public.mimir_experiences(id,project,revision) VALUES ($1,'upgrade',1)",
        &[&id],
    )
    .await?;
    tx.execute("INSERT INTO public.mimir_experience_versions(experience_id,revision,payload) VALUES ($1,1,'{}')", &[&id]).await?;
    let history = json!({"decision":"accept","candidates":[{"kind":"pattern","key":"original"}]});
    tx.execute("INSERT INTO public.mimir_review_versions(experience_id,revision,experience_revision,payload) VALUES ($1,1,1,$2)", &[&id,&history]).await?;
    tx.batch_execute(include_str!(
        "../../core/migrations/019_procedure_reinforcement.sql"
    ))
    .await?;
    let row = tx
        .query_one(
            "SELECT payload FROM public.mimir_review_versions WHERE experience_id=$1",
            &[&id],
        )
        .await?;
    assert_eq!(row.get::<_, serde_json::Value>(0), history);
    let write = "INSERT INTO public.mimir_review_versions(experience_id,revision,experience_revision,payload) VALUES ($1,2,1,$2)";
    let cited = json!({"decision":"reinforce","reviewer":"judge","rationale":"Observed success"});
    for invalid in [json!({}),cited.clone(),json!({"decision":"reinforce","evidence_index":0,"reviewer":"judge","rationale":" "}),
        json!({"decision":"reinforce","evidence_index":0,"reviewer":"judge","rationale":"copy","candidates":[{}]})].into_iter().chain([json!("0"),json!(-1),json!(0.5),json!(null)].map(|value|{
        let mut payload=cited.clone();
        payload["evidence_index"]=value;
        payload
    })) {
        tx.batch_execute("SAVEPOINT invalid_review").await?;
        let err=tx.execute(write,&[&id,&invalid]).await.unwrap_err();
        assert_eq!(err.as_db_error().unwrap().constraint(),Some("mimir_requires_learning"));
        tx.batch_execute("ROLLBACK TO SAVEPOINT invalid_review").await?;
    }
    let mut valid = cited;
    valid["evidence_index"] = json!(0);
    assert_eq!(tx.execute(write, &[&id, &valid]).await?, 1);
    tx.rollback().await?;
    Ok(())
}
