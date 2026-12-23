//! Real watcher and MCP processes with a disposable PostgreSQL and fixture model.
use isolation::SeedLegacyBeliefs;
use mimir_core::{
    config::Config,
    learning::{Experience, Outcome},
    MimirService,
};
use serde_json::Value;
use std::{fs, os::unix::fs::PermissionsExt, path::Path, process::Stdio, time::Duration};
use tokio::{
    net::{TcpListener, TcpSocket, TcpStream},
    process::Command,
};
use uuid::Uuid;

fn observed(project: &str, problem: &str) -> Experience<()> {
    use mimir_core::proposal::{Evidence, Proposal};
    Proposal {
        project: project.into(),
        problem: problem.into(),
        conditions: vec![format!("isolated run {}", Uuid::new_v4())],
        decision: "inspect the stored result".into(),
        reasoning: "verify a durable change".into(),
        expectation: "one published result".into(),
        observation: "one result found".into(),
        outcome: Outcome::Success,
        lesson: "read back after publication".into(),
        applicability: "isolated watcher checks".into(),
        evidence: vec![Evidence::Verification {
            property: "stored result count".into(),
            method: "query".into(),
            expected: "1".into(),
            actual: "1".into(),
        }],
        belief_ids: vec![],
        pattern_id: None,
    }
    .into_experience(())
    .unwrap()
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn question_is_answered_without_writing_a_review_and_survives_restart() {
    let fixture = isolation::fixture();
    let core = Config::load_from_path(&fixture.root.join("config.toml")).unwrap();
    fixture.assert_database(&core.database);
    let service = MimirService::connect(&core).await.unwrap();
    let project = format!("dialogue-{}", Uuid::new_v4());
    let dir = fixture.root.join(&project);
    fs::create_dir(&dir).unwrap();
    let model = dir.join("model.sh");
    let draft_mode = dir.join("draft-mode");
    fs::write(&draft_mode, "").unwrap();
    fs::write(&model, r#"#!/usr/bin/env bash
set -euo pipefail
if [[ $(cat "$(dirname "$0")/draft-mode") == hold ]]; then
  payload=$(cat)
  if [[ $(jq 'any(.tools[]; .name == "prepare_review")' <<<"$payload") == true ]]; then
    echo "$$" > "$(dirname "$0")/held-pid"
    exec sleep 120
  fi
  exec <<<"$payload"
fi
jq -c --rawfile draft_mode "$(dirname "$0")/draft-mode" '
  .experience as $selected |
  (any(.tools[]; .name == "prepare_review")) as $preparing |
  (if $preparing then "prepare_review" else "review_experience" end) as $review_tool |
  (if $preparing and $selected.experience.proposal == null then
    {kind:"call",name:$review_tool,arguments_json:({
      expected_review_revision:$selected.review_revision,
      review:{experience_id:$selected.experience.id,experience_revision:$selected.revision,
        reviewer:"fixture",rationale:"The original evidence cannot support publication.",decision:"reject"}}|tojson)}
   elif $preparing then {kind:"call",name:$review_tool,arguments_json:({
      expected_review_revision:$selected.review_revision,
      review:{experience_id:$selected.experience.id,experience_revision:$selected.revision,
        reviewer:"fixture",rationale:"Used the operator answer and original source.",decision:"accept",evidence_index:0,candidates:[{kind:"pattern",key:"clarify",situation:"The record lacks a decision",approach:"Ask the operator before acting."}]}}|tojson)} else
    {kind:"review",rationale:"Used the recorded evidence.",changes_json:({decision:"accept",evidence_index:0,candidates:[{kind:"pattern",key:"readback",situation:"A write was interrupted",approach:"Read the committed revision"}]}|tojson)} end) as $publication |
  if $selected.experience.context == "Premature completion with no draft" then
    if $preparing then
      if any(.tools[]; .name == "review_experience") or (.instructions | contains("review_experience")) then
        error("publication leaked into draft mode")
      elif any(.tools[]; .name == "prepare_review" and (.description | contains("cannot save"))) | not then
        error("draft tool must explicitly say it cannot save")
      elif $draft_mode == "fresh" and
        (.history[0].tool_results[0].result | (.kind != "answers" or has("conversation") or has("previous_proposal"))) then
        error("retry replayed dialogue instead of starting from evidence")
      elif $draft_mode == "publish" then
        {message:($publication + {name:"review_experience"}),following_messages:[]}
      elif .history[0].tool_results[0].result.kind == "discussion" then
        .history[0].tool_results[0].result as $turn |
        $turn.conversation[-1][1] as $input |
        if $input == "Which lesson?" then
          {message:($publication | .arguments_json |= (fromjson | .review.candidates[0].approach="Choose a scope before retrying" | tojson)),following_messages:[]}
        else
          (if $input == "Only this handler" then "Protect the newer retry"
           elif $input == "Focus on verification" and $turn.previous_proposal.candidates[0].approach == "Protect the newer retry"
             and any($turn.conversation[]; .[1]=="Only this handler") then "Check both response and storage"
           else error("missing turn context") end) as $lesson |
          {message:($publication | .arguments_json |= (fromjson | .review.candidates=[{kind:"pattern",key:"retry",situation:"A delayed read",approach:$lesson}] | tojson)),following_messages:[]}
        end
      elif $draft_mode == "explain" then
        {message:{kind:"explanation",reasoning:"The recorded check supports the finding, but I have returned no draft."},following_messages:[]}
      else {message:$publication,following_messages:[]} end
    else
      {message:{kind:"question",recipient:"user",need:"missing_fact",question:"Which source applies?",context:"The available observations differ."},following_messages:[]}
    end
  elif $selected.experience.context == "Two separate corrections" then
    ([.history[].tool_results[]?.result] | length) as $n |
    if $n == 0 then
      {message:{kind:"explanation",reasoning:"Ready"},following_messages:[]}
    elif $n == 1 and .history[-1].tool_results[0].result.error=="invalid_judge_reply" then
      {message:{kind:"call",name:"get_experience",arguments_json:({id:$selected.experience.id}|tojson)},following_messages:[]}
    elif $n == 2 and .history[-1].tool_results[0].result.experience.id==$selected.experience.id then
      {message:{kind:"question",recipient:"user",need:"missing_fact",question:"Please submit the review",context:"Ready"},following_messages:[]}
    elif $n == 3 and .history[-1].tool_results[0].result.error=="invalid_judge_reply" then
      {message:$publication,following_messages:[]}
    else error("expected one correction for each distinct turn") end
  elif $selected.experience.context == "Invalid batch" then
    if any(.tools[]; .name=="review_experience") then error("model received publication tool")
    elif (.history|length)==0 then
      {message:$publication,following_messages:[{kind:"call",name:"get_experience",arguments_json:"{"}]}
    elif .history[-1].tool_results[0].result.error=="invalid_judge_reply" and
        (.history[-1].tool_results[0].result.message|contains("following_messages[0]")) then
      {message:{kind:"obstacle",recipient:"host",reason:"Ready",requested_remedy:"Please submit"},following_messages:[]}
    else error("missing invalid batch feedback") end
  elif $selected.experience.context == "Ask after save" then
    if (.history|length)==0 then
      {message:$publication,following_messages:[{kind:"question",recipient:"user",need:"decision",question:"Would you like a source document indexed?",context:"The observation has already been reviewed."}]}
    elif .history[-1].tool_results[0].result.error=="invalid_judge_reply" then
      {message:{kind:"review",rationale:"The evidence cannot support this proposal.",changes_json:({decision:"reject"}|tojson)},following_messages:[]}
    else error("expected refusal of the entire batch") end
  elif $selected.experience.context == "Explanation before submission" and (.history|length)==0 then
    {message:{kind:"explanation",reasoning:"Ready to save."},following_messages:[]}
  elif any(.history[]; .tool_results[0].result.error? == "invalid_judge_reply") then
    .response_schema.properties as $schema |
    if ([$schema.following_messages.items.anyOf[].properties.kind.enum[]] | sort) != (if $preparing or $selected.experience.proposal != null then ["call"] else ["call","question"] end) or
       ([$schema.message.anyOf[].properties.kind.enum[]] | sort) != (if $selected.experience.proposal != null then ["call","review"] elif $preparing then ["call","question"] else ["call","question","review"] end) or
       any($schema.message.anyOf[].properties; if .kind.enum[0]=="call" then (.name.enum | index("review_experience")) != null elif .kind.enum[0]=="review" then false else .recipient.enum != ["user"] end)
    then error("missing constrained recovery schema")
    else {message:$publication,following_messages:[]} end
  elif $selected.experience.context == "Needs a follow-up" then
    if ((.history[0].tool_results[0].result.answers // []) | length) >= 2 then
      {message:$publication,following_messages:[]}
    elif ((.history[0].tool_results[0].result.answers // []) | length) == 1 then
      {message:{kind:"question",recipient:"user",need:"missing_fact",question:"Which check verified the outcome?",context:"The first answer settled whether to create a belief."},following_messages:[]}
    else
      {message:{kind:"question",recipient:"user",need:"decision",question:"Should this observation create a belief?",context:"The incident is ready for review."},following_messages:[]}
    end
  elif (.history[0].tool_results[0].result.answers[0].answer // "") == "Use the stored observation; no new belief is needed." then
    {message:{kind:"obstacle",recipient:"host",reason:"The incident is ready for review.",requested_remedy:($review_tool + " without a belief")},following_messages:[]}
  else
    {message:{kind:"question",recipient:"user",need:"decision",question:"Should this observation create a belief?",
      context:"No indexed document passage supports a new belief."},following_messages:[]}
  end'
"#).unwrap();
    fs::set_permissions(&model, fs::Permissions::from_mode(0o700)).unwrap();
    let config = dir.join("config.toml");
    let mut settings: toml::Table =
        toml::from_str(&fs::read_to_string(fixture.root.join("config.toml")).unwrap()).unwrap();
    settings["judge"]
        .as_table_mut()
        .unwrap()
        .insert("project".into(), project.clone().into());
    settings["llm"]["command"] = model.to_str().unwrap().into();
    settings["email"] = toml::Value::try_from(serde_json::json!({"enabled":false})).unwrap();
    fs::write(&config, toml::to_string(&settings).unwrap()).unwrap();
    fs::set_permissions(&config, fs::Permissions::from_mode(0o600)).unwrap();
    let source = Experience {
        id: (),
        project,
        context: "Observed application behavior".into(),
        action: "Checked a stored result".into(),
        outcome: Outcome::Success,
        evidence: vec!["The check completed".into()],
        belief_ids: vec![],
        pattern_id: None,
        proposal: None,
        learning_items: vec![],
    };
    let historical = source.clone();
    let source = service.create_experience(&source).await.unwrap();
    let state = dir.join("state");
    let mut server = start_judge_server(&fixture.mimir, &config, &state);
    wait_for_judge_server(&state).await;
    let db = mimir_core::db::connect(&core.database).await.unwrap();
    let case: Value = db.query_one("SELECT remedy FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=1", &[&source.experience.id]).await.unwrap().get(0);
    assert_eq!(case["remedy"], "answer_question");
    assert!(case["question_id"]
        .as_str()
        .unwrap()
        .parse::<Uuid>()
        .is_ok());
    assert_eq!(
        case["dialogue"]["question"],
        "Should this observation create a belief?"
    );
    assert_eq!(
        service
            .get_experience(source.experience.id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );
    // A window displaying a withdrawn question must not answer its replacement,
    // even when the source, the wording and all previous answers are identical.
    {
        use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
        let id = source.experience.id;
        let mut old = start_repair(&fixture.mimir, &config, &state, id);
        let mut prompt = Vec::new();
        let mut reader = BufReader::new(old.stdout.take().unwrap());
        tokio::time::timeout(Duration::from_secs(30), async {
            while !String::from_utf8_lossy(&prompt).contains("Your answer") {
                assert_ne!(reader.read_until(b'>', &mut prompt).await.unwrap(), 0);
            }
        })
        .await
        .unwrap();
        let replacement = Uuid::new_v4();
        assert_eq!(db.execute("UPDATE mimir_review_repair_cases SET remedy=jsonb_set(remedy,'{question_id}',to_jsonb($2::uuid)) WHERE experience_id=$1 AND source_revision=1", &[&id,&replacement]).await.unwrap(),1);
        old.stdin
            .take()
            .unwrap()
            .write_all(b"obsolete answer\n")
            .await
            .unwrap();
        let refused = old.wait_with_output().await.unwrap();
        assert!(!refused.status.success());
        assert!(String::from_utf8_lossy(&refused.stderr).contains("question changed"));
        let live: Value = db.query_one("SELECT remedy FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=1", &[&id]).await.unwrap().get(0);
        assert_eq!(live["question_id"], replacement.to_string());
        assert_eq!(live["dialogue"], case["dialogue"]);
        assert_eq!(live["answers"], case["answers"]);
    }

    // Restart the server before answering the persisted question.
    server.kill().await.unwrap();
    fs::remove_file(state.join("judge-runtime.json")).unwrap();
    let mut server = start_judge_server(&fixture.mimir, &config, &state);
    wait_for_judge_server(&state).await;
    let status = judge_cli(&fixture.mimir, &state, &["status"]).await;
    let text = String::from_utf8_lossy(&status.stdout);
    assert!(
        text.contains("Last recorded watcher state: waiting for work"),
        "{text}"
    );
    assert!(
        text.contains("Deferred reviews in this snapshot: 1"),
        "{text}"
    );
    let machine = judge_cli(&fixture.mimir, &state, &["status", "--json"]).await;
    let snapshot: Value = serde_json::from_slice(&machine.stdout).unwrap();
    assert_eq!(snapshot["snapshot"], true);
    assert_eq!(snapshot["report"]["block_reason"], "review_deferred");
    let diagnosed = judge_cli(
        &fixture.mimir,
        &state,
        &["diagnose", "--config", config.to_str().unwrap()],
    )
    .await;
    let text = String::from_utf8_lossy(&diagnosed.stdout);
    assert!(
        text.contains("Open the repair to read and answer the question"),
        "{text}"
    );
    assert!(text.contains(&source.experience.id.to_string()), "{text}");

    let output = answer_repair(
        &fixture.mimir,
        &config,
        &state,
        source.experience.id,
        "Use the stored observation; no new belief is needed.\na\n",
    )
    .await;
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(String::from_utf8_lossy(&output.stdout).contains("Your answer is saved"));
    // Answering a historical question cannot turn unstructured evidence into knowledge.
    assert!(service
        .get_experience(source.experience.id)
        .await
        .unwrap()
        .is_none());

    let explained = observed(&historical.project, "Explanation before submission");
    let explained = service.create_experience(&explained).await.unwrap();
    assert_reviewed(&service, explained.experience.id).await;

    let twice = observed(&historical.project, "Two separate corrections");
    let twice = service.create_experience(&twice).await.unwrap();
    assert_reviewed(&service, twice.experience.id).await;

    // Neither the apparently valid first message nor the invalid retry may
    // create a review, repair case, transcript or notification.
    let malformed = observed(&historical.project, "Invalid batch");
    let bad = service
        .create_experience(&malformed)
        .await
        .unwrap()
        .experience
        .id;
    wait_for_state(
        &state.join("judge-status.json"),
        "block_reason",
        "invalid_judge_reply",
    )
    .await;
    let status: Value =
        serde_json::from_slice(&fs::read(state.join("judge-status.json")).unwrap()).unwrap();
    assert!(status["failure_detail"]
        .as_str()
        .unwrap()
        .contains("message.kind: obstacle"));
    assert_ne!(status["operator_needed"], true);
    assert_eq!(
        service
            .get_experience(bad)
            .await
            .unwrap()
            .unwrap()
            .review_revision,
        0
    );
    let counts: (i64, i64, i64) = {
        let row = db
            .query_one(
                "SELECT (SELECT count(*) FROM mimir_review_versions WHERE experience_id=$1),
          (SELECT count(*) FROM mimir_review_repair_cases WHERE experience_id=$1),
          (SELECT count(*) FROM mimir_failed_review_transcripts WHERE experience_id=$1)",
                &[&bad],
            )
            .await
            .unwrap();
        (row.get(0), row.get(1), row.get(2))
    };
    assert_eq!(counts, (0, 0, 0));
    if let Ok(outbox) = fs::read_to_string(state.join("notification-outbox.json")) {
        assert!(!outbox.contains(&bad.to_string()));
    }
    // A forbidden question invalidates even a batch that starts with a valid review.
    let followup = observed(&historical.project, "Ask after save");
    let followup = service
        .create_experience(&followup)
        .await
        .unwrap()
        .experience
        .id;
    tokio::time::timeout(Duration::from_secs(60), async {
        while service.get_experience(followup).await.unwrap().is_some() {
            tokio::time::sleep(Duration::from_millis(25)).await;
        }
    })
    .await
    .expect("the judge must be able to reject after the invalid batch");
    assert!(db
        .query_opt(
            "SELECT 1 FROM mimir_review_repair_cases WHERE experience_id=$1",
            &[&followup]
        )
        .await
        .unwrap()
        .is_none());

    let mut second_question = historical.clone();
    second_question.context = "Needs a follow-up".into();
    let second_question = service.create_experience(&second_question).await.unwrap();
    let id = second_question.experience.id;
    tokio::time::timeout(Duration::from_secs(60), async {
        loop {
            if db.query_opt("SELECT 1 FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=1", &[&id]).await.unwrap().is_some() {
                break;
            }
            tokio::time::sleep(Duration::from_millis(25)).await;
        }
    }).await.expect("watcher did not record the first question");
    let output = answer_repair(
        &fixture.mimir,
        &config,
        &state,
        id,
        "Record only the observation.
",
    )
    .await;
    assert_eq!(output.status.code(), Some(3));
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(text.contains("Your answer is saved"), "{text}");
    assert!(
        text.contains("The judge did not prepare a review. The case is still pending"),
        "{text}"
    );
    assert!(
        text.contains("Question for You: Which check verified the outcome?"),
        "{text}"
    );
    assert!(text.contains("Answer the question with"), "{text}");
    assert!(!text.contains("Inspect this attempt:"), "{text}");
    assert!(db
        .query_opt(
            "SELECT 1 FROM mimir_failed_review_transcripts WHERE experience_id=$1",
            &[&id]
        )
        .await
        .unwrap()
        .is_none());
    let completed = answer_repair(
        &fixture.mimir,
        &config,
        &state,
        id,
        "The saved fixture check.\na\n",
    )
    .await;
    assert!(
        completed.status.success(),
        "{}",
        String::from_utf8_lossy(&completed.stderr)
    );
    assert!(service.get_experience(id).await.unwrap().is_none());

    // Seed pre-existing repair cases before starting the watcher. Structured
    // proposals cannot create new operator questions.
    let legacy = serde_json::json!({"remedy":"edit_review","explanation":"The judge finished a fresh attempt without submitting a review. Supply or correct the review.","detail":"","diagnostic_id":null});
    let held_draft = async || {
        let proposal = observed(&historical.project, "Premature completion with no draft");
        let id = service
            .create_experience(&proposal)
            .await
            .unwrap()
            .experience
            .id;
        db.execute("INSERT INTO mimir_review_repair_cases(experience_id,source_revision,remedy) VALUES($1,1,$2)", &[&id,&legacy]).await.unwrap();
        id
    };
    server.kill().await.unwrap();
    fs::remove_file(state.join("judge-runtime.json")).unwrap();
    let id = held_draft().await;
    server = start_judge_server(&fixture.mimir, &config, &state);
    wait_for_judge_server(&state).await;

    for (mode, reason) in [
        ("explain", "return a draft with prepare_review"),
        ("publish", "requested publication during draft preparation"),
    ] {
        fs::write(&draft_mode, mode).unwrap();
        let refused = answer_repair(&fixture.mimir, &config, &state, id, "\n").await;
        let output = String::from_utf8_lossy(&refused.stdout);
        assert_eq!(refused.status.code(), Some(3), "{output}");
        assert!(output.contains(reason), "{output}");
        assert!(!output.contains("[a] approve this review"), "{output}");
        assert_eq!(
            service
                .get_experience(id)
                .await
                .unwrap()
                .unwrap()
                .reviewed_revision,
            0
        );
    }
    fs::write(&draft_mode, "").unwrap();

    let left = answer_repair(&fixture.mimir, &config, &state, id, "\n").await;
    let output = String::from_utf8_lossy(&left.stdout);
    assert_eq!(left.status.code(), Some(3), "{output}");
    assert!(
        output.contains("Proposed review for source revision 1"),
        "{output}"
    );
    assert!(
        output.contains("Used the operator answer and original source."),
        "{output}"
    );
    assert!(
        output.contains("Recorded evidence for this revision"),
        "{output}"
    );
    assert!(
        output.contains("[a] approve this review, [Enter] leave pending"),
        "{output}"
    );
    assert!(output.contains("No review was saved"), "{output}");
    assert!(!output.contains("Supply or correct the review"), "{output}");
    assert_eq!(
        service
            .get_experience(id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );

    // Keep a second displayed copy open while the first approval publishes.
    use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
    async fn at_approval(mut applicant: tokio::process::Child) -> tokio::process::Child {
        let mut output = BufReader::new(applicant.stdout.take().unwrap());
        let mut preview = Vec::new();
        tokio::time::timeout(Duration::from_secs(60), async {
            loop {
                assert_ne!(
                    output.read_until(b'>', &mut preview).await.unwrap(),
                    0,
                    "{}",
                    String::from_utf8_lossy(&preview)
                );
                if String::from_utf8_lossy(&preview).contains("[a] approve this review") {
                    break;
                }
            }
        })
        .await
        .expect("preparation did not reach its approval prompt");
        applicant
    }

    // A new obligation can replace an old one without changing either revision.
    let mut superseded = at_approval(start_repair(&fixture.mimir, &config, &state, id)).await;
    let changed = serde_json::json!({"remedy":"restore_client","explanation":"Offline","detail":"","diagnostic_id":null});
    let replace_case = "UPDATE mimir_review_repair_cases SET remedy=$2 WHERE experience_id=$1 AND source_revision=1";
    assert_eq!(db.execute(replace_case, &[&id, &changed]).await.unwrap(), 1);
    superseded
        .stdin
        .take()
        .unwrap()
        .write_all(b"a\n")
        .await
        .unwrap();
    let refused = superseded.wait_with_output().await.unwrap();
    assert!(!refused.status.success());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("outstanding case changed"));
    assert_eq!(
        service
            .get_experience(id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );
    assert_eq!(db.execute(replace_case, &[&id, &legacy]).await.unwrap(), 1);
    let mut applicant = at_approval(start_repair(&fixture.mimir, &config, &state, id)).await;
    assert_eq!(
        service
            .get_experience(id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );

    let approved = answer_repair(&fixture.mimir, &config, &state, id, "a\n").await;
    let stdout = String::from_utf8_lossy(&approved.stdout);
    assert!(
        approved.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&approved.stderr)
    );
    assert!(
        stdout.contains("PostgreSQL confirmed the review"),
        "{stdout}"
    );
    assert_reviewed(&service, id).await;
    applicant
        .stdin
        .take()
        .unwrap()
        .write_all(b"a\n")
        .await
        .unwrap();
    let stale = applicant.wait_with_output().await.unwrap();
    assert!(!stale.status.success());
    assert!(String::from_utf8_lossy(&stale.stderr)
        .contains("review changed after the repair was prepared"));
    let history = service.experience_history(id).await.unwrap();
    assert_eq!(history["reviews"].as_array().unwrap().len(), 1);
    assert_eq!(
        history["reviews"][0]["payload"]["rationale"],
        "Used the operator answer and original source."
    );
    server.kill().await.unwrap();
    fs::remove_file(state.join("judge-runtime.json")).unwrap();
    let interactive = held_draft().await;
    server = start_judge_server(&fixture.mimir, &config, &state);
    wait_for_judge_server(&state).await;
    exercise_judge_terminal(
        &fixture.mimir,
        &config,
        &state,
        interactive,
        &service,
        &draft_mode,
    )
    .await;

    // Explicit preparation of a missing review still requires confirmation.
    // Actual host handoffs are exercised in the automatic recovery test.
    server.kill().await.unwrap();
    fs::remove_file(state.join("judge-runtime.json")).unwrap();
    let id = held_draft().await;
    server = start_judge_server(&fixture.mimir, &config, &state);
    wait_for_judge_server(&state).await;
    let retry = || {
        JudgeTerminal::launch(
            &fixture.mimir,
            &config,
            &state,
            &[
                "repair",
                "--experience",
                &id.to_string(),
                "--revision",
                "1",
                "--retry",
            ],
        )
    };
    fs::write(&draft_mode, "hold").unwrap();
    let mut abandoned = retry();
    abandoned.see("Waiting for judge").await;
    cancel_waiting_draft(&mut abandoned, &draft_mode, true).await;
    let preserved: Value = db.query_one("SELECT remedy FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=1", &[&id]).await.unwrap().get(0);
    assert_eq!(preserved, legacy);
    fs::write(&draft_mode, "fresh").unwrap();
    let mut cli = retry();
    cli.see("Save exactly these changes?").await;
    cli.send("r");
    assert_eq!(cli.child.wait().await.unwrap().code(), Some(3));
    assert_eq!(
        service
            .get_experience(id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );

    let mut browser = JudgeTerminal::launch(&fixture.mimir, &config, &state, &["diagnose"]);
    browser.see("Handoff").await;
    browser.send("\r");
    browser.see("Enter Retry from original evidence").await;
    fs::write(&draft_mode, "publish").unwrap();
    browser.send("\r");
    browser.see("requested publication").await;
    assert_eq!(
        service
            .get_experience(id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );
    fs::write(&draft_mode, "fresh").unwrap();
    browser.send("\r");
    browser.see("Save exactly these changes?").await;
    assert_eq!(
        service
            .get_experience(id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );
    browser.send("\x13");
    browser.see("Saved the selected proposal").await;
    assert_reviewed(&service, id).await;
    assert_eq!(
        service.experience_history(id).await.unwrap()["reviews"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert!(db
        .query_opt(
            "SELECT 1 FROM mimir_review_repair_cases WHERE experience_id=$1",
            &[&id]
        )
        .await
        .unwrap()
        .is_none());
    server.kill().await.unwrap();
}

async fn judge_cli(bin: &str, state: &Path, args: &[&str]) -> std::process::Output {
    let (command, rest) = args.split_first().unwrap();
    Command::new(bin)
        .args(["judge", command, "--state-dir"])
        .arg(state)
        .args(rest)
        .output()
        .await
        .unwrap()
}

async fn answer_repair(
    bin: &str,
    config: &Path,
    state: &Path,
    id: Uuid,
    answer: &str,
) -> std::process::Output {
    use tokio::io::AsyncWriteExt;

    let mut child = start_repair(bin, config, state, id);
    child
        .stdin
        .take()
        .unwrap()
        .write_all(answer.as_bytes())
        .await
        .unwrap();
    child.wait_with_output().await.unwrap()
}

fn start_repair(bin: &str, config: &Path, state: &Path, id: Uuid) -> tokio::process::Child {
    Command::new(bin)
        .args(["judge", "repair", "--experience"])
        .arg(id.to_string())
        .args(["--revision", "1", "--config"])
        .arg(config)
        .arg("--state-dir")
        .arg(state)
        .kill_on_drop(true)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap()
}

#[allow(dead_code)]
#[path = "../../../tests/support/isolation.rs"]
mod isolation;

// The watchdog bounds a broken test, while progress depends on an observed
// state change. The watcher itself uses its normal reconnect policy.
async fn wait_for_state(file: &Path, field: &str, value: &str) {
    tokio::time::timeout(Duration::from_secs(60), async {
        loop {
            let state = fs::read(file)
                .ok()
                .and_then(|data| serde_json::from_slice::<Value>(&data).ok());
            if state.as_ref().and_then(|state| state[field].as_str()) == Some(value) {
                return;
            }
            tokio::time::sleep(Duration::from_millis(25)).await;
        }
    })
    .await
    .unwrap_or_else(|_| panic!("{} did not report {field}={value}", file.display()));
}

fn start_judge_server(bin: &str, config: &Path, state: &Path) -> tokio::process::Child {
    let output = config.parent().unwrap();
    Command::new(bin)
        .args(["judge", "watch", "--config"])
        .arg(config)
        .arg("--state-dir")
        .arg(state)
        .kill_on_drop(true)
        .stdout(Stdio::from(
            fs::File::create(output.join("serve.stdout")).unwrap(),
        ))
        .stderr(Stdio::from(
            fs::File::create(output.join("serve.stderr")).unwrap(),
        ))
        .spawn()
        .unwrap()
}

async fn wait_for_judge_server(state: &Path) {
    wait_for_state(
        &state.join("judge-runtime.json"),
        "phase",
        "waiting_for_work",
    )
    .await;
}

async fn assert_reviewed(service: &MimirService, id: Uuid) {
    tokio::time::timeout(Duration::from_secs(60), async {
        loop {
            let stored = service.get_experience(id).await.unwrap().unwrap();
            if stored.reviewed_revision == 1 {
                assert_eq!(stored.review_revision, 1);
                return;
            }
            tokio::time::sleep(Duration::from_millis(25)).await;
        }
    })
    .await
    .expect("watcher did not commit the review");
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn watcher_reopens_cases_whose_host_obstruction_was_fixed() {
    let fixture = isolation::fixture();
    let core = Config::load_from_path(&fixture.root.join("config.toml")).unwrap();
    fixture.assert_database(&core.database);
    let service = MimirService::connect(&core).await.unwrap();
    let db = mimir_core::db::connect(&core.database).await.unwrap();
    let project = format!("restored-host-{}", Uuid::new_v4());
    let dir = fixture.root.join(&project);
    fs::create_dir(&dir).unwrap();
    let state = dir.join("state");
    let config = dir.join("config.toml");
    let model = dir.join("model.sh");
    let belief = service
        .seed_legacy_belief_in_project(
            "A project belief for explanation",
            0.6,
            0.5,
            &project,
            mimir_core::graph::MemoryType::Fact,
        )
        .await
        .unwrap();
    fs::write(dir.join("belief-id"), belief.id.to_string()).unwrap();
    fs::write(
        &model,
        r#"#!/usr/bin/env bash
set -euo pipefail
input=$(cat)
if jq -e '.experience.experience.context=="invalid host request"' <<<"$input" >/dev/null; then
  echo attempt >>"$(dirname "$0")/host-attempts"
  echo '{"message":{"kind":"question","recipient":"host","question":"Please save","context":"Ready"},"following_messages":[]}'
  exit 0
fi
printf '%s' "$input" | jq -c --rawfile belief "$(dirname "$0")/belief-id" '
  .experience as $selected |
  if $selected.experience.context == "legacy explanation" and (.history|length)==0 then
    {message:{kind:"call",name:"explain_belief",arguments_json:({id:$belief}|tojson)},following_messages:[]}
  elif $selected.experience.context == "old learning read" and (.history|length)==0 then
    {message:{kind:"call",name:"query_learning_context",arguments_json:({context:"verification",project:$selected.experience.project}|tojson)},following_messages:[]}
  elif (.history[-1].tool_results[0].result.error // null) != null or
       (.history[-1].tool_results[0].result.status // "") == "needs_correction" then
    error("the valid explanation was rejected")
  else
    {message:{kind:"review",rationale:"Checked the stored observation",changes_json:"{\"decision\":\"accept\",\"evidence_index\":0,\"candidates\":[{\"kind\":\"pattern\",\"key\":\"verify\",\"situation\":\"watcher recovery\",\"approach\":\"read back after publication\"}]}"},following_messages:[]}
  end'
"#,
    )
    .unwrap();
    fs::set_permissions(&model, fs::Permissions::from_mode(0o700)).unwrap();
    let mut settings: toml::Table =
        toml::from_str(&fs::read_to_string(fixture.root.join("config.toml")).unwrap()).unwrap();
    settings["judge"]
        .as_table_mut()
        .unwrap()
        .insert("project".into(), project.clone().into());
    settings["llm"]["command"] = model.to_str().unwrap().into();
    settings["email"] = toml::Value::try_from(serde_json::json!({"enabled":false})).unwrap();
    fs::write(&config, toml::to_string(&settings).unwrap()).unwrap();
    fs::set_permissions(&config, fs::Permissions::from_mode(0o600)).unwrap();
    let make = |context: &str| observed(&project, context);
    let mut ids = Vec::new();
    for (context, events) in [
        (
            "legacy correction",
            serde_json::json!([
            {"kind":"automatic_review_correction","tool":"review_experience"},
            {"kind":"tool_result","tool":"review_experience","detail":{"status":"needs_correction",
                "fault":{"code":"quotation_mismatch"}}}]),
        ),
        (
            "legacy explanation",
            serde_json::json!([
            {"kind":"tool_request","tool":"explain_belief","detail":{"id":belief.id}},
            {"kind":"tool_rejection","tool":"explain_belief","detail":"invalid explain limit"}]),
        ),
        (
            "requires user decision",
            serde_json::json!([
            {"kind":"automatic_review_correction","tool":"review_experience"},
            {"kind":"tool_result","tool":"review_experience","detail":{"status":"needs_input","reason":"The sources disagree about the actor."}}]),
        ),
        (
            "old learning read",
            serde_json::json!([
                {"kind":"tool_request","tool":"query_learning_context","detail":{"project":project,"context":"verification"}},
                {"kind":"tool_error","tool":"query_learning_context","detail":"MCP tool returned an unclassified isError result"}
            ]),
        ),
        (
            "historical oversized search",
            serde_json::json!([
                {"kind":"tool_result","tool":"query_document","detail":["a".repeat(5655200)]},
                {"kind":"tool_result","tool":"query_learning_context","detail":{"beliefs":["b".repeat(1816582)]}},
                {"kind":"model_error","detail":{"process":{"stderr":"Input exceeds the maximum length"}}}
            ]),
        ),
    ] {
        let id = service
            .create_experience(&make(context))
            .await
            .unwrap()
            .experience
            .id;
        db.execute(
            "INSERT INTO mimir_review_repair_cases(experience_id,source_revision,remedy)
            VALUES($1,1,$2)",
            &[
                &id,
                &serde_json::json!({"remedy":if context=="historical oversized search" {"choose_backend"} else if context=="old learning read" {"restore_client"} else {"edit_review"},
                "explanation":context,"detail":if context=="old learning read" {"MCP tool returned an unclassified isError result"} else {context},"diagnostic_id":null}),
            ],
        )
        .await
        .unwrap();
        db.execute(
            "INSERT INTO mimir_failed_review_transcripts
            (attempt_key,experience_id,source_revision,transcript) VALUES($1,$2,1,$3)",
            &[
                &format!("legacy-{id}"),
                &id,
                &serde_json::json!({"events":events,"readback":"pending"}),
            ],
        )
        .await
        .unwrap();
        ids.push(id);
    }
    for remedy in [
        serde_json::json!({"remedy":"edit_review","explanation":"The judge delegated a tool action to its host and stopped without submitting a review.","detail":"","diagnostic_id":null}),
        serde_json::json!({"remedy":"answer_question","explanation":"legacy","detail":"","question_id":Uuid::new_v4(),"dialogue":{"kind":"question","recipient":"host","question":"Save","context":"Ready"}}),
        serde_json::json!({"remedy":"answer_question","explanation":"legacy","detail":"","question_id":Uuid::new_v4(),"dialogue":{"kind":"obstacle","recipient":"host","reason":"Ready","requested_remedy":"Save"},"answers":[{"answer":"preserved"}]}),
    ] {
        let id = service
            .create_experience(&make("automatic recovery"))
            .await
            .unwrap()
            .experience
            .id;
        db.execute("INSERT INTO mimir_review_repair_cases(experience_id,source_revision,remedy) VALUES($1,1,$2)",&[&id,&remedy]).await.unwrap();
        ids.push(id);
    }
    // A prior evaluator labelled its obstacles as requests to the user.
    // Reproduce a mixed outbox with paused and deliverable incidents. Never
    // connect to SMTP. The watcher itself has mail disabled for this check.
    use mimir_notifications::{config::EmailConfig, Event, EventStatus, Notifier};
    let mail: EmailConfig = serde_json::from_value(serde_json::json!({
        "enabled":true,"host":"127.0.0.1","port":1,"tls":"starttls",
        "from":"sender@example.test","to":["owner@example.test"],"auth":"none"
    }))
    .unwrap();
    fs::create_dir(&state).unwrap();
    fs::set_permissions(&state, fs::Permissions::from_mode(0o700)).unwrap();
    let notifier = Notifier::new(&mail, &state).unwrap();
    let mut keys = Vec::new();
    for n in 0..60 {
        let id = service
            .create_experience(&make("legacy user obstacle"))
            .await
            .unwrap()
            .experience
            .id;
        let question = Uuid::new_v4();
        let remedy = serde_json::json!({
            "remedy":"answer_question","explanation":"legacy","detail":"",
            "question_id":question,"dialogue":{"kind":"obstacle","recipient":"user",
            "reason":format!("legacy reason {n}"),"requested_remedy":"Review pending"}
        });
        db.execute("INSERT INTO mimir_review_repair_cases(experience_id,source_revision,remedy) VALUES($1,1,$2)", &[&id,&remedy]).await.unwrap();
        let key = format!("review/{id}/1/question/{question}");
        notifier
            .enqueue(&Event {
                source: "judge-review".into(),
                incident_key: key.clone(),
                status: EventStatus::Failure {
                    code: "review_needs_answer".into(),
                    summary: "Old obstacle".into(),
                },
                details: None,
            })
            .unwrap();
        keys.push(key);
        ids.push(id);
    }
    notifier
        .set_reminder_hold("judge-review", "review_needs_answer", &keys[..50], true)
        .unwrap();
    assert_eq!(
        notifier.active_failures("judge-review").unwrap().len(),
        keys.len()
    );
    let mut watcher = Command::new(&fixture.mimir)
        .args(["judge", "watch", "--config"])
        .arg(&config)
        .arg("--state-dir")
        .arg(&state)
        .stdout(Stdio::from(
            fs::File::create(dir.join("watch.stdout")).unwrap(),
        ))
        .stderr(Stdio::from(
            fs::File::create(dir.join("watch.stderr")).unwrap(),
        ))
        .kill_on_drop(true)
        .spawn()
        .unwrap();
    // Wait for progress across the batch, independent of scheduling order.
    let mut pending = ids.clone();
    pending.remove(2);
    while !pending.is_empty() {
        let completed=tokio::time::timeout(Duration::from_secs(60),async {
            loop {
                let rows = db.query("SELECT id, review_revision FROM mimir_experiences WHERE id=ANY($1) AND reviewed_revision=1", &[&pending]).await.unwrap();
                if !rows.is_empty() {
                    break rows;
                }
                tokio::time::sleep(Duration::from_millis(100)).await;
            }
        }).await.unwrap_or_else(|_|panic!("watcher stalled with {} pending",pending.len()));
        for row in completed {
            assert_eq!(row.get::<_, i64>(1), 1);
            pending.retain(|id| *id != row.get::<_, Uuid>(0));
        }
    }
    wait_for_state(
        &state.join("judge-runtime.json"),
        "phase",
        "waiting_for_work",
    )
    .await;
    assert_eq!(
        service
            .get_experience(ids[2])
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );
    assert!(notifier.active_failures("judge-review").unwrap().is_empty());
    assert!(notifier.pending_ids().unwrap().is_empty());
    // Named diagnostics remain available for a genuine historical hold.
    let row = db
        .query_one(
            "SELECT id, transcript FROM mimir_failed_review_transcripts WHERE experience_id=$1",
            &[&ids[2]],
        )
        .await
        .unwrap();
    let transcript_id: Uuid = row.get(0);
    let transcript: Value = row.get(1);
    let readback = Command::new(&fixture.mimir)
        .args(["judge", "diagnostics", "--json", "--config"])
        .arg(&config)
        .arg("--state-dir")
        .arg(&state)
        .args(["--id", &transcript_id.to_string()])
        .output()
        .await
        .unwrap();
    assert!(readback.status.success());
    let output: Value = serde_json::from_slice(&readback.stdout).unwrap();
    assert_eq!(output["trace"]["transcript"], transcript);
    let readable = Command::new(&fixture.mimir)
        .args(["judge", "diagnostics", "--config"])
        .arg(&config)
        .arg("--state-dir")
        .arg(&state)
        .args(["--id", &transcript_id.to_string()])
        .output()
        .await
        .unwrap();
    assert!(readable.status.success());
    let explanation = String::from_utf8(readable.stdout).unwrap();
    assert!(explanation.contains("Why it stopped: The sources disagree about the actor."));
    assert!(explanation.contains("Open the current repair"));
    assert!(!explanation.contains("\"events\""));

    let held: Vec<Uuid> = db
        .query(
            "SELECT experience_id FROM mimir_review_repair_cases WHERE experience_id=ANY($1)",
            &[&ids],
        )
        .await
        .unwrap()
        .iter()
        .map(|row| row.get(0))
        .collect();
    assert_eq!(held, vec![ids[2]], "a genuine user decision must stay held");
    let invalid = service
        .create_experience(&make("invalid host request"))
        .await
        .unwrap()
        .experience
        .id;
    wait_for_state(
        &state.join("judge-status.json"),
        "block_reason",
        "invalid_judge_reply",
    )
    .await;
    let other = service
        .create_experience(&make("new independent work"))
        .await
        .unwrap()
        .experience
        .id;
    assert_reviewed(&service, other).await;
    wait_for_judge_server(&state).await;
    assert_eq!(
        fs::read_to_string(dir.join("host-attempts"))
            .unwrap()
            .lines()
            .count(),
        2
    );
    assert_eq!(
        service
            .get_experience(invalid)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );
    assert!(db.query_opt("SELECT 1 FROM mimir_review_repair_cases WHERE experience_id=$1 UNION ALL SELECT 1 FROM mimir_failed_review_transcripts WHERE experience_id=$1",&[&invalid]).await.unwrap().is_none());
    watcher.kill().await.unwrap();
    watcher.wait().await.unwrap();
    service.delete_project(&project).await.unwrap();
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn watcher_recovers_at_startup_and_after_listener_loss() {
    let fixture = isolation::fixture();
    let core = Config::load_from_path(&fixture.root.join("config.toml")).unwrap();
    fixture.assert_database(&core.database);
    let service = MimirService::connect(&core).await.unwrap();
    let control = mimir_core::db::connect(&core.database).await.unwrap();
    let project = format!("watch-reconnect-{}", Uuid::new_v4());
    let dir = fixture.root.join(&project);
    fs::create_dir(&dir).unwrap();
    let state = dir.join("state");
    let status = state.join("judge-status.json");
    let runtime = state.join("judge-runtime.json");
    let config = dir.join("config.toml");
    let model = dir.join("model.sh");
    let mcp_wrapper = dir.join("mcp-wrapper.sh");
    let block_batch = dir.join("block-batch");
    fs::write(
        &mcp_wrapper,
        r#"#!/usr/bin/env bash
set -euo pipefail
if [[ -e "$1" ]]; then
    echo "fixture interrupts MCP startup" >&2
    exit 1
fi
exec "$2"
"#,
    )
    .unwrap();
    fs::set_permissions(&mcp_wrapper, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(
        &model,
        r#"#!/usr/bin/env bash
set -euo pipefail
jq -c 'if (.history | length) > 0 then {message:{kind:"completion_claim",explanation:"The review is saved."},following_messages:[]}
  else {message:{kind:"review",rationale:"Verified fixture observation",changes_json:"{\"decision\":\"accept\",\"evidence_index\":0,\"candidates\":[{\"kind\":\"pattern\",\"key\":\"verify\",\"situation\":\"watcher recovery\",\"approach\":\"read back after publication\"}]}"},following_messages:[]} end'
"#,
    )
    .unwrap();
    fs::set_permissions(&model, fs::Permissions::from_mode(0o700)).unwrap();

    // Reserve a port without listening, so PostgreSQL is genuinely refused.
    // Start forwarding to the verified disposable PostgreSQL only after the
    // watcher has recorded the refusal.
    let socket = TcpSocket::new_v4().unwrap();
    socket.bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let mut database = fixture.database_config();
    let upstream = ("127.0.0.1", database.port);
    database.port = socket.local_addr().unwrap().port();
    let passfile = dir.join("pgpass");
    let original_pass = fs::read_to_string(fixture.root.join("test.pgpass")).unwrap();
    let (_, remainder) = original_pass
        .strip_prefix("127.0.0.1:")
        .unwrap()
        .split_once(':')
        .unwrap();
    fs::write(
        &passfile,
        format!("127.0.0.1:{}:{remainder}", database.port),
    )
    .unwrap();
    fs::set_permissions(&passfile, fs::Permissions::from_mode(0o600)).unwrap();
    database.pgpassfile = Some(passfile.to_str().unwrap().into());

    let mut settings: toml::Table =
        toml::from_str(&fs::read_to_string(fixture.root.join("config.toml")).unwrap()).unwrap();
    settings.insert("database".into(), toml::Value::try_from(database).unwrap());
    let judge = settings["judge"].as_table_mut().unwrap();
    judge.insert("project".into(), project.clone().into());
    judge.insert("mcp_command".into(), mcp_wrapper.to_str().unwrap().into());
    judge.insert(
        "mcp_args".into(),
        toml::Value::Array(vec![
            block_batch.to_str().unwrap().into(),
            fixture.mcp.clone().into(),
        ]),
    );
    settings["llm"]["command"] = toml::Value::String(model.to_str().unwrap().into());
    fs::write(&config, toml::to_string(&settings).unwrap()).unwrap();
    fs::set_permissions(&config, fs::Permissions::from_mode(0o600)).unwrap();

    let new_experience = || observed(&project, "watcher reconnect fixture");
    let first = service
        .create_experience(&new_experience())
        .await
        .unwrap()
        .experience;
    let mut watcher = Command::new(&fixture.mimir)
        .args(["judge", "watch", "--config"])
        .arg(&config)
        .arg("--state-dir")
        .arg(&state)
        .stdout(Stdio::from(
            fs::File::create(dir.join("watch.stdout")).unwrap(),
        ))
        .stderr(Stdio::from(
            fs::File::create(dir.join("watch.stderr")).unwrap(),
        ))
        .kill_on_drop(true)
        .spawn()
        .unwrap();
    wait_for_state(&status, "block_reason", "database_unavailable").await;
    let diagnostic = Command::new(&fixture.mimir)
        .args(["judge", "diagnose", "--config"])
        .arg(&config)
        .arg("--state-dir")
        .arg(&state)
        .output()
        .await
        .unwrap();
    fs::write(dir.join("diagnose.stdout"), &diagnostic.stdout).unwrap();
    fs::write(dir.join("diagnose.stderr"), &diagnostic.stderr).unwrap();
    assert!(diagnostic.status.success());
    let diagnostic = String::from_utf8(diagnostic.stdout).unwrap();
    assert!(
        diagnostic.contains("The watcher could not connect to PostgreSQL")
            && diagnostic.contains("retries automatically")
    );

    let listener = socket.listen(128).unwrap();
    let outage_report = fs::read(&status).unwrap();
    // Observe retries while PostgreSQL is still unreachable. Closing an
    // accepted connection before the handshake keeps the outage active.
    for _ in 0..2 {
        let (connection, _) = tokio::time::timeout(Duration::from_secs(60), listener.accept())
            .await
            .expect("watcher did not retry the connection")
            .unwrap();
        drop(connection);
    }
    // An explicit retry must not reopen the same outage or emit another
    // failure email/log. Exercise actual signals, not just the episode helper.
    for _ in 0..2 {
        assert_eq!(
            unsafe { libc::kill(watcher.id().unwrap() as i32, libc::SIGHUP) },
            0
        );
        let (connection, _) = tokio::time::timeout(Duration::from_secs(60), listener.accept())
            .await
            .expect("watcher did not honor explicit retry")
            .unwrap();
        drop(connection);
    }
    assert_eq!(fs::read(&status).unwrap(), outage_report);
    let proxy = tokio::spawn(async move {
        while let Ok((mut incoming, _)) = listener.accept().await {
            tokio::spawn(async move {
                let mut outgoing = TcpStream::connect(upstream).await.unwrap();
                let _ = tokio::io::copy_bidirectional(&mut incoming, &mut outgoing).await;
            });
        }
    });
    assert_reviewed(&service, first.id).await;
    wait_for_state(&runtime, "phase", "waiting_for_work").await;

    // Close the actual LISTEN session. After observing the outage report,
    // queue another review before the watcher has a new subscription.
    let subscription = control.query_one(
        "SELECT pid FROM pg_stat_activity WHERE usename = current_user AND datname = current_database() AND query = 'LISTEN mimir_review_work'",
        &[],
    ).await.unwrap().get::<_, i32>(0);
    let terminated: bool = control
        .query_one("SELECT pg_terminate_backend($1)", &[&subscription])
        .await
        .unwrap()
        .get(0);
    assert!(terminated);
    wait_for_state(&status, "block_reason", "database_unavailable").await;
    let second = service
        .create_experience(&new_experience())
        .await
        .unwrap()
        .experience;
    assert_reviewed(&service, second.id).await;
    wait_for_state(&runtime, "phase", "waiting_for_work").await;

    // A blocked batch must keep listening for the database going away.
    // Removing the marker is deliberately separate from the watched config.
    fs::write(&block_batch, "").unwrap();
    let third = service
        .create_experience(&new_experience())
        .await
        .unwrap()
        .experience;
    wait_for_state(&runtime, "phase", "awaiting_repair").await;
    let subscription = control.query_one(
        "SELECT pid FROM pg_stat_activity WHERE usename = current_user AND datname = current_database() AND query = 'LISTEN mimir_review_work'",
        &[],
    ).await.unwrap().get::<_, i32>(0);
    fs::remove_file(&block_batch).unwrap();
    let terminated: bool = control
        .query_one("SELECT pg_terminate_backend($1)", &[&subscription])
        .await
        .unwrap()
        .get(0);
    assert!(terminated);
    wait_for_state(&status, "block_reason", "database_unavailable").await;
    assert_reviewed(&service, third.id).await;
    wait_for_state(&runtime, "phase", "waiting_for_work").await;

    let pid = watcher.id().unwrap() as i32;
    assert_eq!(unsafe { libc::kill(pid, libc::SIGTERM) }, 0);
    assert!(watcher.wait().await.unwrap().success());
    proxy.abort();
    let stderr = fs::read_to_string(dir.join("watch.stderr")).unwrap();
    assert_eq!(
        stderr
            .matches("PostgreSQL is unavailable; Mimir will retry")
            .count(),
        3,
        "expected one message for each outage"
    );
    assert_eq!(
        stderr
            .matches("PostgreSQL connection restored; database readback confirmed.")
            .count(),
        3,
        "each outage requires exactly one verified recovery report"
    );
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn watcher_recovers_review_failures_without_stalling() {
    let fixture = isolation::fixture();
    let fixture_config = fixture.root.join("config.toml");
    let core = Config::load_from_path(&fixture_config).unwrap();
    fixture.assert_database(&core.database);
    let service = MimirService::connect(&core).await.unwrap();

    let project = "watch-review-rejection";
    let dir = fixture.root.join(project);
    fs::create_dir(&dir).unwrap();
    let state = dir.join("state");
    let runtime = state.join("judge-runtime.json");
    let config = dir.join("config.toml");
    let model = dir.join("model.sh");
    let global = service
        .seed_legacy_belief(
            "global context for review scope fixture",
            0.6,
            0.5,
            mimir_core::graph::MemoryType::Fact,
        )
        .await
        .unwrap();
    fs::write(dir.join("global-id"), global.id.to_string()).unwrap();
    let _repair_target = service
        .seed_legacy_belief_in_project(
            "eligible project belief for the repair fixture",
            0.6,
            0.5,
            project,
            mimir_core::graph::MemoryType::Fact,
        )
        .await
        .unwrap();
    fs::write(
        &model,
        r#"#!/usr/bin/env bash
set -euo pipefail
jq -c --rawfile global "$(dirname "$0")/global-id" --rawfile repaired "$(dirname "$0")/retry-id" '
  def call($name; $args):
    {message:{kind:"call",name:$name,arguments_json:($args|tojson)},following_messages:[]};
  def review($extra): .experience as $selected |
    (if $selected.experience.proposal != null then {decision:"accept",evidence_index:0,candidates:[{kind:"pattern",key:"readback",situation:"A write was interrupted",approach:"Read the committed revision"}]} + $extra else $extra end) as $extra |
    (if any(.tools[]; .name == "prepare_review") then "prepare_review" else "review_experience" end) as $name |
    if $name=="review_experience" then {message:{kind:"review",rationale:"Verified fixture observation",changes_json:($extra|tojson)},following_messages:[]}
    else call($name; {expected_review_revision:$selected.review_revision,
      review:({experience_id:$selected.experience.id,experience_revision:$selected.revision,
        reviewer:"test",rationale:"Verified fixture observation"} + $extra)}) end;
  def invalid:
    {assessments:[{target:{candidate_key:"missing"},scope:"fixture",rubric:"fixture",
      correctness:{value:0.5,weight:0},usefulness:{value:0,weight:0},
      evidence_indices:[],rationale:"Fixture assessment"}]};
  .experience.experience.context as $context |
  (.history[-1].tool_results[0].result // {}) as $reply |
  if .experience.experience.id == $repaired then review({decision:"reject"})
  elif $context == "reject this review" or $context == "correct the assessment" then
    if (.history|length) == 0 and $context == "reject this review" then
      call("get_experience"; {id:.experience.experience.id})
    elif (.history|length) == 0 or $reply.experience.id == .experience.experience.id then review(invalid)
    elif $reply.error != "invalid_judge_reply" or ($reply.message|contains("missing")|not) then error("missing candidate correction")
    elif $context == "reject this review" then
      {message:{kind:"question",recipient:"user",need:"missing_fact",question:"Which belief applies?",context:"The source lacks a belief reference."},following_messages:[]}
    else review({}) end
  elif $context == "recover from premature done" then
    if (.history|length) == 0 then {message:{kind:"completion_claim",explanation:"Finished."},following_messages:[]}
    elif $reply.error == "invalid_judge_reply" then review({})
    else error("missing submission instruction") end
  elif $context == "assessed a procedure as a belief" then
    if (.history|length) == 0 then
      review(invalid + {candidates:[{kind:"pattern",key:"missing",
        situation:"A job is already running",approach:"Check the existing job"}]})
    elif $reply.error=="invalid_judge_reply" then review({candidates:[{kind:"pattern",key:"missing",situation:"A job is already running",approach:"Check the existing job"}]}) else error("missing correction") end
  else
    if (.history|length) == 0 then call("explain_belief"; {id:$global,limit:1,offset:0})
    elif $reply.fault.path == ["id"] and $reply.fault.code == "wrong_identity"
      then call("get_belief"; {id:$global})
    elif $reply.id == $global then review({})
    else error("missing graph scope correction") end
  end'
"#,
    )
    .unwrap();
    let retry_input = dir.join("retry-id");
    fs::write(&retry_input, "").unwrap();
    fs::set_permissions(&model, fs::Permissions::from_mode(0o700)).unwrap();
    let mut settings: toml::Table =
        toml::from_str(&fs::read_to_string(fixture_config).unwrap()).unwrap();
    settings["judge"]
        .as_table_mut()
        .unwrap()
        .insert("project".into(), project.into());
    settings["llm"]["command"] = model.to_str().unwrap().into();
    let smtp = TcpListener::bind("127.0.0.1:0").await.unwrap();
    settings["email"] = toml::Value::try_from(serde_json::json!({
        "enabled":true, "host":"127.0.0.1", "port":smtp.local_addr().unwrap().port(),
        "tls":"starttls", "auth":"none", "from":"mimir@example.test", "to":["operator@example.test"],
        "timeout_seconds":30, "retry_seconds":3600, "max_attempts":2
    })).unwrap();
    fs::write(&config, toml::to_string(&settings).unwrap()).unwrap();
    fs::set_permissions(&config, fs::Permissions::from_mode(0o600)).unwrap();

    let historical = |context: &str| Experience {
        id: (),
        project: project.into(),
        context: context.into(),
        action: "record isolated observation".into(),
        outcome: Outcome::Success,
        evidence: vec!["fixture evidence".into()],
        belief_ids: vec![],
        pattern_id: None,
        proposal: None,
        learning_items: vec![],
    };
    let experience = |context: &str| observed(project, context);
    let rejected = service
        .create_experience(&historical("reject this review"))
        .await
        .unwrap()
        .experience
        .id;
    let next = service
        .create_experience(&experience("recover from premature done"))
        .await
        .unwrap()
        .experience
        .id;
    let corrected = service
        .create_experience(&experience("correct the assessment"))
        .await
        .unwrap()
        .experience
        .id;
    // A status file from 3.2.0 lacks the guided-repair marker. The pending
    // revision retained by that version must be selected by this watcher.
    fs::create_dir(&state).unwrap();
    fs::set_permissions(&state, fs::Permissions::from_mode(0o700)).unwrap();
    let old_status = state.join("judge-status.json");
    fs::write(
        &old_status,
        serde_json::json!({
            "status":"blocked", "selected":1, "confirmed":0, "corrected":0,
            "pending":1, "unavailable":0, "recorded_at":0,
            "deferred_reviews":[{"id":next,"revision":1}]
        })
        .to_string(),
    )
    .unwrap();
    fs::set_permissions(&old_status, fs::Permissions::from_mode(0o600)).unwrap();

    let mut transcript_db = mimir_core::db::connect(&core.database).await.unwrap();
    // Transaction rollback releases this lock even if the test fails.
    let outage = transcript_db.transaction().await.unwrap();
    outage
        .batch_execute("LOCK TABLE mimir_failed_review_transcripts IN ACCESS EXCLUSIVE MODE")
        .await
        .unwrap();

    let mut watcher = Command::new(&fixture.mimir)
        .args(["judge", "watch", "--config"])
        .arg(&config)
        .arg("--state-dir")
        .arg(&state)
        .stdout(Stdio::from(
            fs::File::create(dir.join("watch.stdout")).unwrap(),
        ))
        .stderr(Stdio::from(
            fs::File::create(dir.join("watch.stderr")).unwrap(),
        ))
        .kill_on_drop(true)
        .spawn()
        .unwrap();

    // With no daily-report time configured, the separate mail worker must
    // connect on the failure event itself. Withhold the SMTP banner while
    // verifying that the watcher still saves the unrelated reviews.
    let (mail_connection, _) = tokio::time::timeout(Duration::from_secs(60), smtp.accept())
        .await
        .expect("the failure alert must start delivery immediately")
        .unwrap();
    assert_reviewed(&service, next).await;
    assert_reviewed(&service, corrected).await;
    wait_for_state(&runtime, "phase", "waiting_for_work").await;
    assert!(!state.join("judge-diagnostics.json").exists());
    let status: Value = serde_json::from_slice(&fs::read(&old_status).unwrap()).unwrap();
    assert!(status.get("transcripts_pending").is_none());
    let log_directory = settings["logging"]["directory"].as_str().unwrap();
    let log = fs::read_to_string(Path::new(log_directory).join("mimir.log")).unwrap();
    assert!(log.contains("reason=review_needs_answer"));
    assert!(log
        .lines()
        .any(|line| line.contains("confirmed=1;") || line.contains("confirmed=2;")));
    assert!(!log.contains("step=model_request"));
    assert_eq!(
        service
            .get_experience(rejected)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );

    outage.rollback().await.unwrap();
    let later = service
        .create_experience(&experience("correct the graph scope"))
        .await
        .unwrap()
        .experience
        .id;
    assert_reviewed(&service, later).await;
    let automatic = service
        .create_experience(&experience("assessed a procedure as a belief"))
        .await
        .unwrap()
        .experience
        .id;
    assert_reviewed(&service, automatic).await;
    wait_for_state(&runtime, "phase", "waiting_for_work").await;

    let history = service.experience_history(automatic).await.unwrap();
    let review = &history["reviews"][0]["payload"];
    assert_eq!(review["candidates"][0]["kind"], "pattern");
    assert_eq!(review["candidates"][0]["key"], "missing");
    assert!(
        review["assessments"].is_null()
            || review["assessments"].as_array().is_some_and(Vec::is_empty)
    );
    let outbox: Value =
        serde_json::from_slice(&fs::read(state.join("notification-outbox.json")).unwrap()).unwrap();
    let automatic_key = format!("review/{automatic}/1");
    assert!(outbox["incidents"]
        .as_object()
        .unwrap()
        .values()
        .all(|incident| incident["incident_key"] != automatic_key));
    let review_key = format!("review/{rejected}/1/question/");
    let incident = outbox["incidents"]
        .as_object()
        .unwrap()
        .values()
        .find(|incident| {
            incident["incident_key"]
                .as_str()
                .is_some_and(|k| k.starts_with(&review_key))
        })
        .unwrap();
    let details = incident["outbox"]["details"].as_str().unwrap();
    assert!(details.contains("Which belief applies?"));
    assert!(details.contains(&format!(
        "mimir judge repair --experience {rejected} --revision 1"
    )));
    assert!(!details.contains("invalid_judge_reply"));
    let saved = transcript_db
        .query(
            "SELECT id, experience_id, transcript FROM mimir_failed_review_transcripts
         WHERE experience_id = ANY($1)",
            &[&vec![rejected, next, corrected, later, automatic]],
        )
        .await
        .unwrap();
    assert!(
        saved.is_empty(),
        "neither questions nor successful reviews are failures"
    );
    let repair = |id: Uuid, revision: &str| {
        let mut command = Command::new(&fixture.mimir);
        command
            .args([
                "judge",
                "repair",
                "--experience",
                &id.to_string(),
                "--revision",
                revision,
                "--config",
            ])
            .arg(&config)
            .arg("--state-dir")
            .arg(&state)
            .kill_on_drop(true);
        command
    };
    let guide = answer_repair(&fixture.mimir, &config, &state, rejected, "\n").await;
    fs::write(dir.join("guide.stdout"), &guide.stdout).unwrap();
    fs::write(dir.join("guide.stderr"), &guide.stderr).unwrap();
    assert!(!guide.status.success());
    let instructions = String::from_utf8(guide.stdout).unwrap();
    assert!(
        instructions.contains("Which belief applies?"),
        "{instructions}"
    );
    assert!(!instructions.contains("[a] approve this review"));

    let file = dir.join("corrected-review.json");
    fs::write(&file, serde_json::json!({
        "experience_id":rejected, "experience_revision":1,
        "reviewer":"operator", "rationale":"The missing reference cannot be verified.", "decision":"reject"
    }).to_string()).unwrap();
    let stale = repair(rejected, "2")
        .arg("--review")
        .arg(&file)
        .output()
        .await
        .unwrap();
    fs::write(dir.join("stale.stdout"), &stale.stdout).unwrap();
    fs::write(dir.join("stale.stderr"), &stale.stderr).unwrap();
    assert!(!stale.status.success());
    assert_eq!(
        service
            .get_experience(rejected)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );

    let applied = repair(rejected, "1")
        .arg("--review")
        .arg(&file)
        .output()
        .await
        .unwrap();
    fs::write(dir.join("repair.stdout"), &applied.stdout).unwrap();
    fs::write(dir.join("repair.stderr"), &applied.stderr).unwrap();
    assert!(
        applied.status.success(),
        "{}",
        String::from_utf8_lossy(&applied.stderr)
    );
    let receipt: Value = serde_json::from_slice(&applied.stdout).unwrap();
    assert_eq!(receipt["status"], "confirmed");
    assert!(service.get_experience(rejected).await.unwrap().is_none());
    drop(mail_connection);

    let retry_id = service
        .create_experience(&historical("reject this review"))
        .await
        .unwrap()
        .experience
        .id;
    tokio::time::timeout(Duration::from_secs(60), async {
        loop {
            let report = fs::read(&old_status)
                .ok()
                .and_then(|data| serde_json::from_slice::<Value>(&data).ok());
            if report.as_ref().is_some_and(|report| {
                report["deferred_reviews"].as_array().is_some_and(|held| {
                    held.iter()
                        .any(|review| review["id"] == retry_id.to_string())
                })
            }) {
                break;
            }
            tokio::time::sleep(Duration::from_millis(25)).await;
        }
    })
    .await
    .expect("the second rejected review should have its own repair case");
    fs::write(&retry_input, retry_id.to_string()).unwrap();
    let retried = repair(retry_id, "1").arg("--retry").output().await.unwrap();
    fs::write(dir.join("retry.stdout"), &retried.stdout).unwrap();
    fs::write(dir.join("retry.stderr"), &retried.stderr).unwrap();
    assert_eq!(retried.status.code(), Some(3));
    assert!(String::from_utf8_lossy(&retried.stdout).contains("No review was saved"));
    let approved = answer_repair(
        &fixture.mimir,
        &config,
        &state,
        retry_id,
        "No belief applies.\na\n",
    )
    .await;
    assert!(
        approved.status.success(),
        "{}",
        String::from_utf8_lossy(&approved.stderr)
    );
    assert!(service.get_experience(retry_id).await.unwrap().is_none());

    assert_eq!(
        unsafe { libc::kill(watcher.id().unwrap() as i32, libc::SIGTERM) },
        0
    );
    assert!(watcher.wait().await.unwrap().success());
    // This global fact is visible to every project sharing the fixture database.
    assert!(service.delete_belief(global.id).await.unwrap());
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn coordinator_runs_independent_work_and_corrects_a_held_attempt() {
    let fixture = isolation::fixture();
    let original_config = fixture.root.join("config.toml");
    let core = Config::load_from_path(&original_config).unwrap();
    fixture.assert_database(&core.database);
    let service = MimirService::connect(&core).await.unwrap();
    let project = format!("coord-{}", Uuid::new_v4().simple());
    let dir = fixture.root.join(&project);
    fs::create_dir(&dir).unwrap();
    let state = dir.join("s");
    let model = dir.join("model.sh");
    fs::write(
        &model,
        r#"#!/usr/bin/env bash
set -euo pipefail
request=$(cat)
work=$(dirname "$0")
if jq -e '.experience.revision == 1 and .experience.experience.context == "held source"' <<<"$request" >/dev/null; then
  printf '%s\n' "$$" >"$work/held"
  while [[ ! -e "$work/release" ]]; do sleep .025; done
fi
jq -c '.experience as $row |
  {message:{kind:"review",rationale:"Checked the selected source.",changes_json:"{\"decision\":\"accept\",\"evidence_index\":0,\"candidates\":[{\"kind\":\"pattern\",\"key\":\"verify\",\"situation\":\"watcher recovery\",\"approach\":\"read back after publication\"}]}"},following_messages:[]}' <<<"$request"
"#,
    )
    .unwrap();
    fs::set_permissions(&model, fs::Permissions::from_mode(0o700)).unwrap();
    let config = dir.join("config.toml");
    let mut settings: toml::Table =
        toml::from_str(&fs::read_to_string(&original_config).unwrap()).unwrap();
    settings["judge"]
        .as_table_mut()
        .unwrap()
        .insert("project".into(), project.clone().into());
    settings["llm"]["command"] = model.to_str().unwrap().into();
    fs::write(&config, toml::to_string(&settings).unwrap()).unwrap();
    fs::set_permissions(&config, fs::Permissions::from_mode(0o600)).unwrap();

    let source = observed(&project, "held source");
    let held = service.create_experience(&source).await.unwrap();
    let mut watcher = Command::new(&fixture.mimir)
        .args(["judge", "watch", "--config"])
        .arg(&config)
        .arg("--state-dir")
        .arg(&state)
        .kill_on_drop(true)
        .stdout(Stdio::from(
            fs::File::create(dir.join("watch.stdout")).unwrap(),
        ))
        .stderr(Stdio::from(
            fs::File::create(dir.join("watch.stderr")).unwrap(),
        ))
        .spawn()
        .unwrap();
    tokio::time::timeout(Duration::from_secs(60), async {
        while !dir.join("held").exists() {
            tokio::time::sleep(Duration::from_millis(25)).await;
        }
    })
    .await
    .expect("first backend did not start");

    let duplicate = Command::new(&fixture.mimir)
        .args(["judge", "watch", "--config"])
        .arg(&config)
        .arg("--state-dir")
        .arg(dir.join("other-state"))
        .kill_on_drop(true)
        .output();
    let duplicate = tokio::time::timeout(Duration::from_secs(5), duplicate)
        .await
        .expect("second server did not promptly refuse")
        .unwrap();
    assert!(!duplicate.status.success());
    assert!(
        String::from_utf8_lossy(&duplicate.stderr).contains("already running"),
        "{}",
        String::from_utf8_lossy(&duplicate.stderr)
    );

    let mut independent = source.clone();
    independent.context = "unrelated source".into();
    independent.proposal.as_mut().unwrap().problem = independent.context.clone();
    let independent = service.create_experience(&independent).await.unwrap();
    assert_reviewed(&service, independent.experience.id).await;
    assert_eq!(
        service
            .get_experience(held.experience.id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );
    assert!(!dir.join("release").exists());

    let mut corrected = held.experience;
    corrected.context = "corrected source".into();
    corrected.proposal.as_mut().unwrap().problem = corrected.context.clone();
    let corrected = service.record_experience(&corrected, 1).await.unwrap();
    tokio::time::timeout(Duration::from_secs(60), async {
        loop {
            let current = service
                .get_experience(corrected.experience.id)
                .await
                .unwrap()
                .unwrap();
            if current.reviewed_revision == 2 {
                assert_eq!(current.review_revision, 1);
                break;
            }
            tokio::time::sleep(Duration::from_millis(25)).await;
        }
    })
    .await
    .expect("corrected revision did not commit independently");
    let held_pid: i32 = fs::read_to_string(dir.join("held"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    tokio::time::timeout(Duration::from_secs(60), async {
        while unsafe { libc::kill(held_pid, 0) } == 0 {
            tokio::time::sleep(Duration::from_millis(25)).await;
        }
    })
    .await
    .expect("superseded backend was not reaped");

    watcher.kill().await.unwrap();
    watcher.wait().await.unwrap();
    let mut repair = Command::new(&fixture.mimir);
    repair
        .args(["judge", "repair", "--config"])
        .arg(&config)
        .arg("--state-dir")
        .arg(&state)
        .arg("--experience")
        .arg(corrected.experience.id.to_string())
        .args(["--revision", "2"])
        .kill_on_drop(true);
    let failure = tokio::time::timeout(Duration::from_secs(5), repair.output())
        .await
        .expect("repair waited for an absent watcher")
        .unwrap();
    assert!(!failure.status.success());
    assert!(
        String::from_utf8_lossy(&failure.stderr).contains("mimir judge watch"),
        "{}",
        String::from_utf8_lossy(&failure.stderr)
    );

    fs::remove_file(state.join("judge-runtime.json")).unwrap();
    let _replacement = start_judge_server(&fixture.mimir, &config, &state);
    wait_for_judge_server(&state).await;
    let report: Value =
        serde_json::from_slice(&fs::read(state.join("judge-status.json")).unwrap()).unwrap();
    assert_eq!(report["status"], "idle");
    assert_eq!(
        service
            .get_experience(corrected.experience.id)
            .await
            .unwrap()
            .unwrap()
            .review_revision,
        1
    );
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn replacement_owner_reads_a_commit_whose_reply_was_lost() {
    let fixture = isolation::fixture();
    let original_config = fixture.root.join("config.toml");
    let core = Config::load_from_path(&original_config).unwrap();
    fixture.assert_database(&core.database);
    let service = MimirService::connect(&core).await.unwrap();
    let project = format!("ack-{}", Uuid::new_v4().simple());
    let dir = fixture.root.join(&project);
    fs::create_dir(&dir).unwrap();
    let state = dir.join("s");
    let model = dir.join("model.sh");
    fs::write(
        &model,
        r#"#!/usr/bin/env bash
set -euo pipefail
jq -c '.experience as $row |
  {message:{kind:"review",rationale:"Checked the commit witness.",changes_json:"{\"decision\":\"accept\",\"evidence_index\":0,\"candidates\":[{\"kind\":\"pattern\",\"key\":\"verify\",\"situation\":\"watcher recovery\",\"approach\":\"read back after publication\"}]}"},following_messages:[]}'
"#,
    )
    .unwrap();
    let proxy = dir.join("proxy.sh");
    fs::write(
        &proxy,
        r#"#!/usr/bin/env bash
set -euo pipefail
coproc SERVER { exec "$1"; }
incoming=${SERVER[0]}
outgoing=${SERVER[1]}
while IFS= read -r request; do
  printf '%s\n' "$request" >&"$outgoing"
  if ! jq -e 'has("id")' <<<"$request" >/dev/null; then continue; fi
  IFS= read -r -u "$incoming" response
  if jq -e '.params.name == "review_experience"' <<<"$request" >/dev/null; then
    jq -e 'has("result")' <<<"$response" >/dev/null
    touch "$2/committed"
    while IFS= read -r _; do :; done
    exit 0
  fi
  printf '%s\n' "$response"
done
"#,
    )
    .unwrap();
    for path in [&model, &proxy] {
        fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
    }
    let config = dir.join("config.toml");
    let mut settings: toml::Table =
        toml::from_str(&fs::read_to_string(&original_config).unwrap()).unwrap();
    settings["judge"]
        .as_table_mut()
        .unwrap()
        .insert("project".into(), project.clone().into());
    settings["judge"]["mcp_command"] = proxy.to_str().unwrap().into();
    settings["judge"].as_table_mut().unwrap().insert(
        "mcp_args".into(),
        toml::Value::try_from(vec![fixture.mcp.as_str(), dir.to_str().unwrap()]).unwrap(),
    );
    settings["llm"]["command"] = model.to_str().unwrap().into();
    fs::write(&config, toml::to_string(&settings).unwrap()).unwrap();
    fs::set_permissions(&config, fs::Permissions::from_mode(0o600)).unwrap();
    let source = service
        .create_experience(&observed(&project, "recorded result"))
        .await
        .unwrap();
    let mut first = Command::new(&fixture.mimir)
        .args(["judge", "watch", "--config"])
        .arg(&config)
        .arg("--state-dir")
        .arg(&state)
        .kill_on_drop(true)
        .stdout(Stdio::from(
            fs::File::create(dir.join("first.stdout")).unwrap(),
        ))
        .stderr(Stdio::from(
            fs::File::create(dir.join("first.stderr")).unwrap(),
        ))
        .spawn()
        .unwrap();
    tokio::time::timeout(Duration::from_secs(60), async {
        while !dir.join("committed").exists() {
            tokio::time::sleep(Duration::from_millis(25)).await;
        }
    })
    .await
    .expect("the proxy did not receive the saved review before withholding the reply");
    assert_reviewed(&service, source.experience.id).await;

    first.kill().await.unwrap();
    first.wait().await.unwrap();
    fs::remove_file(state.join("judge-runtime.json")).unwrap();
    let _replacement = start_judge_server(&fixture.mimir, &config, &state);
    wait_for_judge_server(&state).await;
    let report: Value =
        serde_json::from_slice(&fs::read(state.join("judge-status.json")).unwrap()).unwrap();
    assert_eq!(report["status"], "idle");
    assert_reviewed(&service, source.experience.id).await;
}

// A real terminal attached to the same isolated watcher and database as
// the non-interactive recovery checks.
struct JudgeTerminal {
    child: tokio::process::Child,
    master: std::fs::File,
}

impl JudgeTerminal {
    fn open(bin: &str, config: &Path, state: &Path, id: Uuid) -> Self {
        Self::launch(
            bin,
            config,
            state,
            &["repair", "--experience", &id.to_string(), "--revision", "1"],
        )
    }
    fn launch(bin: &str, config: &Path, state: &Path, args: &[&str]) -> Self {
        use std::os::fd::FromRawFd;
        let (mut m, mut s) = (-1, -1);
        let mut size = libc::winsize {
            ws_row: 32,
            ws_col: 110,
            ws_xpixel: 0,
            ws_ypixel: 0,
        };
        // SAFETY: openpty returns two fresh owned descriptors. The parent
        // reads nonblocking so a broken terminal cannot stall the fixture.
        let (master, slave) = unsafe {
            assert_eq!(
                libc::openpty(
                    &mut m,
                    &mut s,
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    std::ptr::addr_of_mut!(size)
                ),
                0
            );
            assert_eq!(libc::fcntl(m, libc::F_SETFD, libc::FD_CLOEXEC), 0);
            assert_eq!(libc::fcntl(m, libc::F_SETFL, libc::O_NONBLOCK), 0);
            assert_eq!(libc::fcntl(s, libc::F_SETFD, libc::FD_CLOEXEC), 0);
            (fs::File::from_raw_fd(m), fs::File::from_raw_fd(s))
        };
        let child = Command::new(bin)
            .arg("judge")
            .args(args)
            .arg("--config")
            .arg(config)
            .arg("--state-dir")
            .arg(state)
            .stdin(slave.try_clone().unwrap())
            .stdout(slave.try_clone().unwrap())
            .stderr(slave)
            .kill_on_drop(true)
            .spawn()
            .unwrap();
        Self { child, master }
    }
    fn resize(&self, cols: u16, rows: u16) {
        use std::os::fd::AsRawFd;
        let size = libc::winsize {
            ws_row: rows,
            ws_col: cols,
            ws_xpixel: 0,
            ws_ypixel: 0,
        };
        // SAFETY: the terminal and size are live throughout this ioctl.
        assert_eq!(
            unsafe { libc::ioctl(self.master.as_raw_fd(), libc::TIOCSWINSZ, &size) },
            0
        );
    }
    fn send(&mut self, text: &str) {
        use std::io::Write;
        self.master.write_all(text.as_bytes()).unwrap();
    }
    async fn see(&mut self, expected: &str) {
        use std::io::Read;
        let mut frame = Vec::new();
        let mut buf = [0u8; 8192];
        let result = tokio::time::timeout(Duration::from_secs(45), async {
            loop {
                match self.master.read(&mut buf) {
                    Ok(0) => break false,
                    Ok(n) => {
                        frame.extend_from_slice(&buf[..n]);
                        if String::from_utf8_lossy(&frame).contains(expected) {
                            break true;
                        }
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        tokio::time::sleep(Duration::from_millis(20)).await
                    }
                    Err(_) => break false,
                }
            }
        })
        .await;
        assert!(
            matches!(result, Ok(true)),
            "missing {expected}: {:?}",
            String::from_utf8_lossy(&frame)
        );
    }
}

async fn exercise_judge_terminal(
    bin: &str,
    config: &Path,
    state: &Path,
    id: Uuid,
    service: &MimirService,
    mode: &Path,
) {
    let mut term = JudgeTerminal::open(bin, config, state, id);
    term.see("Why the judge stopped").await;
    term.resize(34, 10);
    term.see("Resize to 40x12").await;
    term.resize(40, 12);
    term.see("Why the judge stopped").await;
    term.resize(110, 32);
    term.see("Enter asks the judge").await;
    term.send("\t");
    term.see("Evidence 0").await;
    term.send("\x1b");
    term.see("Why the judge stopped").await;
    fs::write(mode, "publish").unwrap();
    term.send("Which lesson?\r");
    term.see("requested publication").await;
    fs::write(mode, "").unwrap();
    term.send("\r");
    term.see("Choose a scope before retrying").await;
    term.send("Only this handler\r");
    term.see("Protect the newer retry").await;
    term.send("Focus on verification\r");
    term.see("Check both response and storage").await;
    term.send("\t\t");
    term.see("Previous proposal").await;
    term.send("\x1bOQ");
    term.see("Save exactly these changes?").await;
    assert_eq!(
        service
            .get_experience(id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );
    term.send("r");
    assert_eq!(term.child.wait().await.unwrap().code(), Some(3));
    assert_eq!(
        service
            .get_experience(id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );
    let mut term = JudgeTerminal::open(bin, config, state, id);
    term.see("Why the judge stopped").await;
    fs::write(mode, "hold").unwrap();
    term.send("Hold this turn\r");
    term.see("Waiting for judge").await;
    cancel_waiting_draft(&mut term, mode, false).await;
    term.send("\x15Only this handler\r");
    term.see("Protect the newer retry").await;
    term.send("Focus on verification\r");
    term.see("Check both response and storage").await;
    term.send("\x04");
    term.see("Save exactly these changes?").await;
    term.send("\x13");
    term.see("Saved the selected proposal").await;
    assert!(term.child.wait().await.unwrap().success());
    let history = service.experience_history(id).await.unwrap();
    assert_eq!(history["reviews"].as_array().unwrap().len(), 1);
    assert_eq!(
        history["reviews"][0]["payload"]["candidates"][0]["approach"],
        "Check both response and storage"
    );
}

async fn cancel_waiting_draft(term: &mut JudgeTerminal, mode: &Path, retry: bool) {
    let pid = tokio::time::timeout(Duration::from_secs(30), async {
        loop {
            if let Some(pid) = fs::read_to_string(mode.with_file_name("held-pid"))
                .ok()
                .and_then(|v| v.trim().parse::<i32>().ok())
            {
                break pid;
            }
            tokio::time::sleep(Duration::from_millis(20)).await;
        }
    })
    .await
    .expect("model did not enter the held call");
    assert!(pid > 1);
    fs::write(mode, "").unwrap();
    term.send("\x1b");
    if retry {
        assert_eq!(term.child.wait().await.unwrap().code(), Some(3));
    } else {
        term.see("No changes submitted").await;
    }
    tokio::time::timeout(Duration::from_secs(10), async {
        // SAFETY: signal zero probes existence without sending a signal.
        while unsafe { libc::kill(pid, 0) } == 0 {
            tokio::time::sleep(Duration::from_millis(20)).await;
        }
    })
    .await
    .expect("cancelled model process still running");
    fs::remove_file(mode.with_file_name("held-pid")).unwrap();
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn answered_case_excludes_background_review_until_operator_approval() {
    let fixture = isolation::fixture();
    let core = Config::load_from_path(&fixture.root.join("config.toml")).unwrap();
    fixture.assert_database(&core.database);
    let service = MimirService::connect(&core).await.unwrap();
    let project = format!("answer-hold-{}", Uuid::new_v4());
    let dir = fixture.root.join(&project);
    fs::create_dir(&dir).unwrap();
    let model = dir.join("model.sh");
    fs::write(&model, r#"#!/usr/bin/env bash
set -eu
if [[ -f "$(dirname "$0")/fail-draft" ]]; then
  echo "fixture draft failure" >&2
  exit 1
fi
jq -c '
  .experience as $e |
  if any(.tools[]; .name=="prepare_review") then
    if .history[0].tool_results[0].result.answers[0].answer != "Use the observation" then
      error("saved evidence missing")
    else
      {message:{kind:"call",name:"prepare_review",arguments_json:({
        expected_review_revision:$e.review_revision,
        review:{experience_id:$e.experience.id,experience_revision:$e.revision,
        decision:"accept",evidence_index:0,candidates:[{kind:"pattern",key:"readback",situation:"A write was interrupted",approach:"Read the committed revision"}],reviewer:"fixture",rationale:"Prepared using the saved answer."}}|tojson)},following_messages:[]}
    end
  else
    {message:{kind:"review",rationale:"Background review.",changes_json:({decision:"accept",evidence_index:0,candidates:[{kind:"pattern",key:"readback",situation:"A write was interrupted",approach:"Read the committed revision"}]}|tojson)},following_messages:[]}
  end'
"#).unwrap();
    fs::set_permissions(&model, fs::Permissions::from_mode(0o700)).unwrap();
    let config = dir.join("config.toml");
    let mut settings: toml::Table =
        toml::from_str(&fs::read_to_string(fixture.root.join("config.toml")).unwrap()).unwrap();
    settings["judge"]
        .as_table_mut()
        .unwrap()
        .insert("project".into(), project.clone().into());
    settings["llm"]["command"] = model.to_str().unwrap().into();
    settings["email"] = toml::Value::try_from(serde_json::json!({"enabled":false})).unwrap();
    fs::write(&config, toml::to_string(&settings).unwrap()).unwrap();
    fs::set_permissions(&config, fs::Permissions::from_mode(0o600)).unwrap();
    let source = observed(&project, "Observed application behavior");
    let source = service.create_experience(&source).await.unwrap();
    let state = dir.join("state");
    // Force a scan after the answer transaction and before the next CLI
    // request, without relying on scheduler timing or a live model.
    let id = source.experience.id;
    let question = Uuid::new_v4();
    let saved = serde_json::json!({
        "remedy":"answer_question", "explanation":"Question", "detail":"",
        "question_id":question,
        "answers":[{"question_id":question,"answer":"Use the observation",
            "question":{"kind":"question","recipient":"user","need":"decision",
                        "question":"Which evidence?", "context":"Review pending"}}]
    });
    let db = mimir_core::db::connect(&core.database).await.unwrap();
    db.execute("INSERT INTO mimir_review_repair_cases(experience_id,source_revision,remedy) VALUES($1,1,$2)", &[&id,&saved]).await.unwrap();
    let other = observed(&project, "Unrelated pending work");
    let other = service.create_experience(&other).await.unwrap();
    let mut server = start_judge_server(&fixture.mimir, &config, &state);
    wait_for_judge_server(&state).await;
    assert_reviewed(&service, other.experience.id).await;
    assert_eq!(
        service
            .get_experience(id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0,
        "the watcher published between answer and preparation"
    );
    let fail = dir.join("fail-draft");
    fs::write(&fail, "").unwrap();
    let refused = answer_repair(&fixture.mimir, &config, &state, id, "\n").await;
    assert_eq!(refused.status.code(), Some(3), "{refused:?}");
    fs::remove_file(fail).unwrap();
    let after_failure: Value = db.query_one("SELECT remedy FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=1", &[&id]).await.unwrap().get(0);
    assert_eq!(
        after_failure, saved,
        "failed draft replaced the saved answer"
    );
    let deferred = answer_repair(&fixture.mimir, &config, &state, id, "\n").await;
    assert_eq!(deferred.status.code(), Some(3), "{deferred:?}");
    assert!(String::from_utf8_lossy(&deferred.stdout).contains("Prepared using the saved answer."));
    server.kill().await.unwrap();
    fs::remove_file(state.join("judge-runtime.json")).unwrap();
    let mut server = start_judge_server(&fixture.mimir, &config, &state);
    wait_for_judge_server(&state).await;
    assert_eq!(
        service
            .get_experience(id)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );
    let retained: Value = db.query_one("SELECT remedy FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=1", &[&id]).await.unwrap().get(0);
    assert_eq!(retained, saved);
    let approved = answer_repair(&fixture.mimir, &config, &state, id, "a\n").await;
    assert!(approved.status.success(), "{approved:?}");
    assert_reviewed(&service, id).await;
    server.kill().await.unwrap();

    // The terminal path saves an answer and immediately shows a proposal.
    // Leaving it pending must expose a draft in diagnosis after a restart.
    fs::remove_file(state.join("judge-runtime.json")).unwrap();
    let interactive = observed(&project, "Operator terminal answer");
    let interactive = service
        .create_experience(&interactive)
        .await
        .unwrap()
        .experience
        .id;
    let open = serde_json::json!({
        "remedy":"answer_question","explanation":"Question","detail":"",
        "question_id":Uuid::new_v4(),"dialogue":saved["answers"][0]["question"]
    });
    db.execute("INSERT INTO mimir_review_repair_cases(experience_id,source_revision,remedy) VALUES($1,1,$2)", &[&interactive,&open]).await.unwrap();
    let mut server = start_judge_server(&fixture.mimir, &config, &state);
    wait_for_judge_server(&state).await;
    let mut term = JudgeTerminal::open(&fixture.mimir, &config, &state, interactive);
    term.see("^B save answer").await;
    term.send("Use the observation\x02");
    term.see("Save exactly these changes?").await;
    term.send("r");
    assert_eq!(term.child.wait().await.unwrap().code(), Some(3));
    server.kill().await.unwrap();
    fs::remove_file(state.join("judge-runtime.json")).unwrap();
    let mut server = start_judge_server(&fixture.mimir, &config, &state);
    wait_for_judge_server(&state).await;
    assert_eq!(
        service
            .get_experience(interactive)
            .await
            .unwrap()
            .unwrap()
            .reviewed_revision,
        0
    );
    let mut browser = JudgeTerminal::launch(&fixture.mimir, &config, &state, &["diagnose"]);
    browser.see("Draft").await;
    browser.send("\r");
    browser.see("Your answer is saved").await;
    browser.send("\r");
    browser.see("Save exactly these changes?").await;
    browser.send("\x13");
    browser.see("Saved the selected proposal").await;
    assert_reviewed(&service, interactive).await;
    server.kill().await.unwrap();
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn watcher_reinforces_a_procedure_without_publishing_a_copy() {
    let fixture = isolation::fixture();
    let core = Config::load_from_path(&fixture.root.join("config.toml")).unwrap();
    fixture.assert_database(&core.database);
    let service = MimirService::connect(&core).await.unwrap();
    let project = format!("reinforcement-{}", Uuid::new_v4());
    let dir = fixture.root.join(&project);
    fs::create_dir(&dir).unwrap();
    let state = dir.join("state");
    let config = dir.join("config.toml");
    let model = dir.join("model.sh");
    fs::write(&model, r#"#!/usr/bin/env bash
set -euo pipefail
jq -ce '
  .experience.experience as $e |
  if (.instructions | contains("reinforce") | not) then error("missing reinforcement instructions")
  elif (.history|length)==0 then
    {message:{kind:"call",name:"query_learning_context",arguments_json:({context:"publication verification",project:$e.project}|tojson)},following_messages:[]}
  elif any(.history[-1].tool_results[0].result.patterns[]; .pattern.id == $e.pattern_id) then
    {message:{kind:"review",rationale:"A separate read verified a single stored result using the recorded procedure.",changes_json:({decision:"reinforce",evidence_index:0}|tojson)},following_messages:[]}
  else error("original procedure not found") end'
"#).unwrap();
    fs::set_permissions(&model, fs::Permissions::from_mode(0o700)).unwrap();
    let mut settings: toml::Table =
        toml::from_str(&fs::read_to_string(fixture.root.join("config.toml")).unwrap()).unwrap();
    settings["judge"]
        .as_table_mut()
        .unwrap()
        .insert("project".into(), project.clone().into());
    settings["llm"]["command"] = model.to_str().unwrap().into();
    settings["email"] = toml::Value::try_from(serde_json::json!({"enabled":false})).unwrap();
    fs::write(&config, toml::to_string(&settings).unwrap()).unwrap();
    fs::set_permissions(&config, fs::Permissions::from_mode(0o600)).unwrap();

    let pattern = service
        .add_pattern_in_project(
            "publication verification",
            "read back the stored result",
            0.5,
            Some(&project),
        )
        .await
        .unwrap();
    let mut proposal = *observed(&project, "verify the write").proposal.unwrap();
    proposal.pattern_id = Some(pattern.id);
    let incident = service
        .create_experience(&proposal.into_experience(()).unwrap())
        .await
        .unwrap();
    let mut server = start_judge_server(&fixture.mimir, &config, &state);
    let id = incident.experience.id;
    assert_reviewed(&service, id).await;
    let status = service.learning_review(id).await.unwrap();
    assert_eq!(status["review"]["decision"], "reinforce");
    assert_eq!(status["review"]["reviewer"], "mimir-judge");
    let context = service
        .query_learning_context("publication verification", &project, None)
        .await
        .unwrap();
    let result = context
        .patterns
        .iter()
        .find(|p| p.pattern.id == pattern.id)
        .unwrap();
    assert_eq!((result.successes, result.failures), (1, 0));
    assert_eq!(result.observed_success_probability, 2.0 / 3.0);
    let patterns = service.list_patterns(Some(&project)).await.unwrap();
    assert_eq!(
        patterns
            .iter()
            .filter(|p| p.project.as_ref() == Some(&project))
            .count(),
        1
    );
    server.kill().await.unwrap();
    service.delete_project(&project).await.unwrap();
}
