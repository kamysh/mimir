mod learning;
#[cfg(test)]
mod learning_cycle_test;
mod protocol;
mod transport;
use mimir_core::catalogue as operation;
#[cfg(test)]
mod cancellation_test;
#[cfg(test)]
mod corrections_test;
#[cfg(test)]
mod retrieval_report_test;
use anyhow::{Context, Result};
use serde::ser::{SerializeMap, SerializeSeq};
use serde::{Serialize, Serializer};
use serde_json::{json, Value};
use tokio::io::AsyncWriteExt;
use tracing::error;

use mimir_core::{
    config::Config,
    graph::{Belief, EdgeType, MemoryType},
    learning::IndependentProvenance,
    validation::Refusal,
    MimirService,
};

async fn connected_service<'a>(
    slot: &'a mut Option<MimirService>,
    cfg: &Config,
) -> Result<&'a MimirService> {
    match slot {
        Some(service) => {
            service.reconnect_database_if_closed(cfg).await?;
            Ok(service)
        }
        None => Ok(slot.insert(MimirService::connect(cfg).await?)),
    }
}

fn database_recovery_reply(error: &anyhow::Error, guidance: &str) -> Value {
    json!({
        "status": "needs_input",
        "reason": format!("{error:#}"),
        "next_action": guidance,
        "interaction": "ask_user"
    })
}

#[cfg(test)]
async fn call_connected_tool(
    slot: &mut Option<MimirService>,
    cfg: &Config,
    tool_name: &str,
    arguments: &Value,
) -> Result<Value> {
    call_ordered_tool(slot, cfg, tool_name, arguments, None).await
}

async fn call_ordered_tool(
    slot: &mut Option<MimirService>,
    cfg: &Config,
    tool_name: &str,
    arguments: &Value,
    order: Option<&FieldOrder>,
) -> Result<Value> {
    // Decode before any connection, migration or provider effect.
    admit_ordered(tool_name, arguments, order)?;
    if tool_name == "learning_capabilities" {
        return Ok(learning::capabilities());
    }
    let connection = connected_service(slot, cfg)
        .await
        .context("Could not connect to PostgreSQL");
    let service = match connection {
        Ok(service) => service,
        Err(error) => {
            return Ok(database_recovery_reply(
                &error,
                "Resubmit the request after the database is available. The tool did not run.",
            ));
        }
    };

    // Dispatch once. A write may already have committed if its reply was lost.
    match dispatch_admitted(service, tool_name, arguments).await {
        Err(error) if error.is::<UnknownTool>() || error.is::<Refusal>() => Err(error),
        Err(error) if service.database_connection_lost(&error).await => {
            Ok(database_recovery_reply(
                &error,
                "The tool may have changed stored data. Verify its outcome before resubmitting.",
            ))
        }
        result => result,
    }
}

// ---------------------------------------------------------------------------
// JSON-RPC helpers
// ---------------------------------------------------------------------------

fn ok_response(id: &Value, result: Value) -> Value {
    json!({ "jsonrpc": "2.0", "id": id, "result": result })
}

fn err_response(id: &Value, code: i64, message: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": { "code": code, "message": message }
    })
}

#[cfg(test)]
use mimir_core::json_input::RequestJson;
use mimir_core::json_input::{FieldOrder, OrderedRequest};

/// Put the information an agent can use first in belief results. Keep this at
/// the MCP text boundary: serde_json::Value otherwise sorts keys alphabetically.
struct AgentJson<'a>(&'a Value);

impl Serialize for AgentJson<'_> {
    fn serialize<S>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        match self.0 {
            Value::Array(items) => {
                let mut seq = serializer.serialize_seq(Some(items.len()))?;
                for item in items {
                    seq.serialize_element(&AgentJson(item))?;
                }
                seq.end()
            }
            Value::Object(fields) => {
                let mut map = serializer.serialize_map(Some(fields.len()))?;
                const FIRST_BELIEF_FIELDS: &[&str] = &[
                    "content",
                    "id",
                    "project",
                    "memory_type",
                    "probability",
                    "confidence",
                    "created_at",
                    "last_activated_at",
                    "evidence",
                ];
                const POSTERIOR_FIELDS: &[&str] = &["alpha", "beta", "alpha0", "beta0"];
                let is_belief = fields.contains_key("content")
                    && fields.contains_key("id")
                    && fields.contains_key("alpha")
                    && fields.contains_key("beta");
                if is_belief {
                    for key in FIRST_BELIEF_FIELDS {
                        if let Some(value) = fields.get(*key) {
                            map.serialize_entry(key, &AgentJson(value))?;
                        }
                    }
                }
                for (key, value) in fields {
                    if !is_belief
                        || (!FIRST_BELIEF_FIELDS.contains(&key.as_str())
                            && !POSTERIOR_FIELDS.contains(&key.as_str()))
                    {
                        map.serialize_entry(key, &AgentJson(value))?;
                    }
                }
                if is_belief {
                    for key in POSTERIOR_FIELDS {
                        if let Some(value) = fields.get(*key) {
                            map.serialize_entry(key, &AgentJson(value))?;
                        }
                    }
                }
                map.end()
            }
            other => other.serialize(serializer),
        }
    }
}

fn agent_json_text(value: &Value) -> serde_json::Result<String> {
    serde_json::to_string(&AgentJson(value))
}

const MAX_SEARCH_RESULT_BYTES: usize = 1024 * 1024;

#[cfg(test)]
fn tool_result_text(tool: &str, value: &Value) -> serde_json::Result<String> {
    encode_tool_result(tool, value).map(|(text, _)| text)
}

fn encode_tool_result(tool: &str, value: &Value) -> serde_json::Result<(String, bool)> {
    let text = agent_json_text(value)?;
    if matches!(tool, "query_document" | "query_learning_context")
        && text.len() > MAX_SEARCH_RESULT_BYTES
    {
        return Ok((
            agent_json_text(&json!({
                "status": "needs_correction",
                "code": "result_too_large",
                "tool": tool,
                "actual_bytes": text.len(),
                "max_bytes": MAX_SEARCH_RESULT_BYTES,
                "reason": "The serialized search result exceeds the MCP tool result limit.",
                "next_action": "Retry with a smaller positive limit or a narrower search. If one result is still too large, refine the query or project scope."
            }))?,
            true,
        ));
    }
    Ok((
        text,
        matches!(
            value.get("status").and_then(Value::as_str),
            Some("needs_input" | "needs_correction")
        ),
    ))
}

#[cfg(test)]
mod admission_tests {
    use super::*;
    fn refusal(tool: &str, args: Value) -> mimir_core::validation::Fault {
        admit_tool_arguments(tool, &args)
            .expect_err("invalid request reached dispatch")
            .downcast::<Refusal>()
            .expect("admission must return a structured correction")
            .fault
    }

    const ID: &str = "41727370-8047-4e99-91dd-7955a1485bf0";

    fn review_args() -> Value {
        json!({"review":{"experience_id":ID,"experience_revision":1,"reviewer":"reader","decision":"accept","evidence_index":0,"rationale":"observed"},
            "expected_review_revision":0})
    }

    fn proposal() -> Value {
        json!({"project":"p","problem":"empty runs","conditions":["filter"],"decision":"inspect","reasoning":"check coverage","expectation":"one","observation":"none","outcome":"failure","lesson":"check count","applicability":"CI","evidence":[{"type":"verification","property":"count","method":"log","expected":"1","actual":"0"}]})
    }

    #[test]
    fn all_six_evidence_shapes_require_each_named_field() {
        let examples = [
            json!({"type":"measurement","metric":"latency","unit":"ms","value":0.25,"conditions":"warm"}),
            json!({"type":"comparison","metric":"latency","unit":"ms","baseline":20,"result":14,"conditions":"warm"}),
            json!({"type":"verification","property":"population","method":"count","expected":"3","actual":"3"}),
            json!({"type":"failure","operation":"open","error":"not found","diagnostic":"missing file"}),
            json!({"type":"user_feedback","decision":"show output","feedback":"suppress it"}),
            json!({"type":"counterexample","claim":"always ordered","conditions":"ties","observation":"shuffled"}),
        ];
        let mut args = json!({"experience":proposal(),"expected_revision":0});
        for example in examples {
            args["experience"]["evidence"] = json!([example]);
            admit_tool_arguments("record_experience", &args).unwrap();
            for field in example.as_object().unwrap().keys() {
                let mut missing = args.clone();
                missing["experience"]["evidence"][0]
                    .as_object_mut()
                    .unwrap()
                    .remove(field);
                assert!(
                    admit_tool_arguments("record_experience", &missing).is_err(),
                    "accepted missing {field}"
                );
                let mut blank = args.clone();
                blank["experience"]["evidence"][0][field] = json!("   ");
                assert!(
                    admit_tool_arguments("record_experience", &blank).is_err(),
                    "accepted blank {field}"
                );
            }
            args["experience"]["evidence"] = json!([example, example]);
            assert!(admit_tool_arguments("record_experience", &args).is_err());
        }
    }

    #[test]
    fn a_final_decision_cannot_hide_an_empty_or_conflicting_action() {
        let mut args = review_args();
        for decision in ["accept", "confirm", "contradict", "reject", "duplicate"] {
            args["review"]["decision"] = json!(decision);
            assert!(admit_tool_arguments("review_experience", &args).is_err());
        }
        args["review"]
            .as_object_mut()
            .unwrap()
            .remove("evidence_index");
        admit_tool_arguments("review_experience", &args).unwrap();
        args["review"]["feedback"] = json!([{"belief_id":ID,"weight":0.5,"verdict":"support"}]);
        assert!(admit_tool_arguments("review_experience", &args).is_err());
        args["review"]["decision"] = json!("contradict");
        args["review"]["evidence_index"] = json!(0);
        assert!(admit_tool_arguments("review_experience", &args).is_err());
        args["review"]["feedback"][0]["verdict"] = json!("defeat");
        admit_tool_arguments("review_experience", &args).unwrap();
    }

    #[test]
    fn structured_contract_rejects_superseded_fields() {
        let args = json!({"expected_revision":0,"experience":proposal()});
        admit_tool_arguments("record_experience", &args).unwrap();
        for (name, value) in [
            ("source", json!("agent_report")),
            ("outcome", json!("unknown")),
            ("lesson", json!(" ")),
            ("conditions", json!([])),
            (
                "evidence",
                json!([{"type":"verification","property":"count"}]),
            ),
            (
                "evidence",
                json!([{"type":"measurement","value":"1","metric":"time","unit":"ms","conditions":"idle"}]),
            ),
            ("source_records", json!([])),
            ("evidence", json!([])),
            ("evidence", json!([" "])),
        ] {
            let mut bad = args.clone();
            bad["experience"][name] = value;
            assert!(
                admit_tool_arguments("record_experience", &bad).is_err(),
                "{name} accepted"
            );
        }
        let mut review = review_args();
        review["review"]["source_coverage"] = json!([]);
        assert!(admit_tool_arguments("review_experience", &review).is_err());
        let mut bad = args;
        bad["experience"]["learning_items"] = json!([{"kind":"decision","key":"one","actor":"user","statement":"run","conditions":"now","source_ref":"unused"}]);
        assert!(admit_tool_arguments("record_experience", &bad).is_err());
    }

    #[test]
    fn revisions_must_fit_and_leave_room_to_advance_before_dispatch() {
        use mimir_core::validation::{Code, Segment};
        let mut experience = proposal();
        experience["id"] = json!(ID);
        for (tool, field, mut args) in [
            ("review_experience", "expected_review_revision", {
                let mut valid = review_args();
                valid["review"]["candidates"] = json!([{"kind":"pattern","key":"filter","situation":"CI","approach":"verify the count"}]);
                valid
            }),
            (
                "record_experience",
                "expected_revision",
                json!({"experience":experience}),
            ),
        ] {
            for revision in [
                json!(i64::MIN),
                json!(-1),
                json!(i64::MAX),
                json!(1_u64 << 63),
                json!(u64::MAX),
            ] {
                args[field] = revision;
                let fault = refusal(tool, args.clone());
                assert_eq!(fault.path, [Segment::Key(field.into())]);
                assert_eq!(fault.code, Code::InvalidNumber);
            }
            args[field] = json!(i64::MAX - 1);
            admit_tool_arguments(tool, &args).unwrap();
        }
        let mut args = review_args();
        args["review"]["experience_revision"] = json!(1_u64 << 63);
        let fault = refusal("review_experience", args);
        assert_eq!(fault.code, Code::InvalidNumber);
        assert_eq!(
            fault.path,
            [
                Segment::Key("review".into()),
                Segment::Key("experience_revision".into())
            ]
        );
    }

    #[test]
    fn decode_both_review_arguments_before_checking_content() {
        use mimir_core::validation::{Code, Segment};
        let k = |s: &str| Segment::Key(s.into());
        let valid = json!({"kind":"pattern","key":"first","situation":"s","approach":"a"});
        for (field, value, path, code) in [
            (
                "experience_revision",
                json!(0),
                vec![k("experience_revision")],
                Code::StaleRevision,
            ),
            ("reviewer", json!(" "), vec![k("reviewer")], Code::EmptyText),
            (
                "rationale",
                json!(""),
                vec![k("rationale")],
                Code::EmptyText,
            ),
            (
                "candidates",
                json!([valid,{"kind":"pattern","key":"second","situation":"","approach":"a"}]),
                vec![k("candidates"), Segment::Index(1), k("situation")],
                Code::EmptyText,
            ),
            (
                "candidates",
                json!([{"kind":"belief","key":"claim","content":"x","memory_type":"Working","supporting_passage_id":ID}]),
                vec![k("candidates"), Segment::Index(0), k("memory_type")],
                Code::UnsupportedCombination,
            ),
        ] {
            let mut args = review_args();
            args["review"][field] = value;
            let fault = refusal("review_experience", args.clone());
            assert_eq!(fault.path, [vec![k("review")], path].concat());
            assert_eq!(fault.code, code);
            args.as_object_mut()
                .unwrap()
                .remove("expected_review_revision");
            let missing = refusal("review_experience", args.clone());
            assert_eq!(missing.path, [k("expected_review_revision")]);
            assert_eq!(missing.message, "required field is missing");
            for (revision, expected) in [
                (json!(false), Code::MalformedInput),
                (json!(-1), Code::InvalidNumber),
            ] {
                args["expected_review_revision"] = revision;
                let fault = refusal("review_experience", args.clone());
                assert_eq!(fault.path, [k("expected_review_revision")]);
                assert_eq!(fault.code, expected);
            }
        }
    }

    #[test]
    fn candidate_passage_is_checked_when_present_and_required_for_creation() {
        use mimir_core::validation::{Code, Segment};
        let mut args = review_args();
        args["review"]["candidates"] = json!([
            {"kind":"pattern","key":"first","situation":"s","approach":"a"},
            {"kind":"belief","key":"lesson","content":"claim","memory_type":"Fact"}
        ]);
        // Only the service can distinguish a new belief from an existing key.
        assert!(
            admit_tool_arguments("review_experience", &args).is_err(),
            "two candidates are never one decision"
        );
        args["review"]["candidates"]
            .as_array_mut()
            .unwrap()
            .remove(0);
        admit_tool_arguments("review_experience", &args).unwrap();
        args.as_object_mut()
            .unwrap()
            .remove("expected_review_revision");
        let missing = refusal("review_experience", args.clone());
        assert_eq!(
            missing.path,
            [Segment::Key("expected_review_revision".into())]
        );
        for value in [Value::Null, json!("invalid")] {
            args["review"]["candidates"][0]["supporting_passage_id"] = value;
            let invalid = refusal("review_experience", args.clone());
            assert_eq!(invalid.code, Code::MalformedInput);
            assert_eq!(
                invalid.path,
                [
                    Segment::Key("review".into()),
                    Segment::Key("candidates".into()),
                    Segment::Index(0),
                    Segment::Key("supporting_passage_id".into())
                ]
            );
        }
    }

    #[test]
    fn probability_bounds_and_field_diagnostics_follow_the_wire_contract() {
        use mimir_core::validation::{Code, Segment};
        let edge = json!({"from_id":ID,"to_id":ID});
        for (tool, mut args, field) in [
            ("record_support", edge.clone(), "weight"),
            ("record_cause", edge.clone(), "weight"),
            ("record_defeat", edge, "weight"),
            (
                "record_contradiction",
                json!({"id_a":ID,"id_b":ID}),
                "weight",
            ),
            (
                "add_evidence",
                json!({"belief_id":ID,"chunk_id":ID}),
                "weight",
            ),
            (
                "insert_pattern",
                json!({"situation":"s","approach":"a"}),
                "success_rate",
            ),
        ] {
            for value in [-1.25, 1.25] {
                args[field] = json!(value);
                let fault = refusal(tool, args.clone());
                assert_eq!(fault.path, [Segment::Key(field.into())]);
                assert_eq!(fault.code, Code::InvalidNumber);
                assert_eq!(fault.message, format!("{field} must be between 0 and 1"));
            }
        }
        for (tool, args, reason) in [
            ("get_belief", json!({}), "required field is missing"),
            ("record_experience", json!({}), "required field is missing"),
            ("review_experience", json!({}), "required field is missing"),
            ("insert_belief", json!({}), "required field is missing"),
            (
                "review_experience",
                json!({"review":{}}),
                "required field is missing",
            ),
            (
                "list_beliefs",
                json!({"limit":0}),
                "limit must be greater than zero",
            ),
            ("list_beliefs", json!({"offset":1}), "offset requires limit"),
        ] {
            assert_eq!(refusal(tool, args).message, reason);
        }
    }

    #[test]
    fn repeated_fields_are_rejected_before_their_values_can_be_dispatched() {
        for (request, field) in [
            (r#"{"id":"first","id":"second"}"#, "id"),
            (
                r#"{"arguments":{"probability":0.2,"probability":0.8}}"#,
                "probability",
            ),
            (r#"{"candidates":[{"weight":1,"weight":2}]}"#, "weight"),
        ] {
            let error = serde_json::from_str::<RequestJson>(request).err().unwrap();
            assert!(error.to_string().contains(field));
            assert!(error.to_string().contains("resubmit"));
        }
        let RequestJson(corrected) =
            serde_json::from_str(r#"{"arguments":{"probability":0.8}}"#).unwrap();
        assert_eq!(corrected, json!({"arguments":{"probability":0.8}}));
    }

    #[test]
    fn positional_feedback_is_refused_at_its_original_index() {
        use mimir_core::validation::{Refusal, Segment};
        let id = "00000000-0000-4000-8000-000000000001";
        let args = json!({"expected_review_revision":0, "review":{
            "experience_id":id,"experience_revision":1,"reviewer":"reader","decision":"accept","evidence_index":0,"rationale":"observed",
            "feedback":[{"belief_id":id,"verdict":"support","weight":1.0},[id,"support",1.0]]
        }});
        let error = admit_tool_arguments("review_experience", &args).unwrap_err();
        assert_eq!(
            error.downcast_ref::<Refusal>().unwrap().fault.path,
            vec![
                Segment::Key("review".into()),
                Segment::Key("feedback".into()),
                Segment::Index(1)
            ]
        );
    }

    #[test]
    fn advertised_effects_cover_every_tool() {
        let tools = tools_list();
        let tools = tools.as_array().unwrap();
        assert_eq!(tools.len(), operation::Operation::ALL.len());
        for tool in tools {
            let name = tool["name"].as_str().unwrap();
            let read = matches!(
                name,
                "get_belief"
                    | "list_beliefs"
                    | "list_patterns"
                    | "get_contradictions"
                    | "get_evidence"
                    | "query_intervention"
                    | "query_relevant"
                    | "query_document"
                    | "query_learning_context"
                    | "get_learning_review"
                    | "learning_capabilities"
                    | "get_lesson_assessment"
                    | "lesson_assessment_history"
                    | "explain_belief"
                    | "pending_experiences"
                    | "get_experience"
                    | "experience_history"
            );
            let append = matches!(
                name,
                "insert_belief"
                    | "insert_pattern"
                    | "record_cause"
                    | "record_support"
                    | "record_contradiction"
            );
            let external = matches!(
                name,
                "query_relevant"
                    | "query_document"
                    | "query_learning_context"
                    | "load_document"
                    | "clear_document"
                    | "insert_belief"
                    | "review_experience"
            );
            assert_eq!(
                tool["annotations"],
                json!({
                    "readOnlyHint": read, "destructiveHint": !read && !append,
                    "idempotentHint": read, "openWorldHint": external
                }),
                "{name}"
            );
        }
    }

    #[test]
    fn registered_operations_match_the_advertised_tools() {
        let advertised = tools_list();
        let names = advertised
            .as_array()
            .unwrap()
            .iter()
            .map(|tool| tool["name"].as_str().unwrap())
            .collect::<std::collections::BTreeSet<_>>();
        let registered = operation::Operation::ALL
            .iter()
            .map(|operation| operation.wire())
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(names, registered);
        assert_eq!(names.len(), operation::Operation::ALL.len());
        for operation in operation::Operation::ALL {
            assert_eq!(
                operation::Operation::parse(operation.wire()),
                Some(*operation)
            );
        }
    }

    #[tokio::test]
    async fn malformed_nested_arguments_are_correctable_before_connecting() {
        let config: Config = serde_json::from_value(
            json!({"database":{"host":"127.0.0.1","port":1,"dbname":"unused","user":"unused"}}),
        )
        .unwrap();
        let mut service = None;
        for (tool, args) in [
            ("list_beliefs", json!({"offset":1})),
            ("pending_experiences", json!({"exclude_ids":["invalid"]})),
            (
                "review_experience",
                json!({"expected_review_revision":0,"review":{}}),
            ),
            ("query_relevant", json!({"context":"x","limit":null})),
            (
                "query_relevant",
                json!({"context":"x","evidence_per_belief":null}),
            ),
        ] {
            let err = super::call_connected_tool(&mut service, &config, tool, &args)
                .await
                .unwrap_err();
            assert!(!err.downcast_ref::<Refusal>().unwrap().fault.path.is_empty());
            assert!(service.is_none());
        }
    }

    #[test]
    fn decoder_visits_every_advertised_field_once() {
        for tool in super::tools_list().as_array().unwrap() {
            let name = tool["name"].as_str().unwrap();
            let properties = tool["inputSchema"]["properties"].as_object().unwrap();
            let mut fields = super::decoder_fields(name).to_vec();
            if fields.is_empty() && properties.len() <= 1 {
                continue;
            }
            fields.sort_unstable();
            let mut expected = properties.keys().map(String::as_str).collect::<Vec<_>>();
            expected.sort_unstable();
            assert_eq!(fields, expected, "{name}");
        }
    }

    #[test]
    fn argument_faults_follow_wire_then_decoder_order() {
        use mimir_core::validation::{Code, Segment};
        let key = |s: &str| Segment::Key(s.into());
        for (name, raw, path, code) in [
            (
                "insert_belief",
                r#"{"zz":1,"aa":2}"#,
                vec![key("zz")],
                Code::MalformedInput,
            ),
            (
                "insert_belief",
                "{}",
                vec![key("provenance")],
                Code::MalformedInput,
            ),
            (
                "insert_pattern",
                r#"{"situation":false}"#,
                vec![key("situation")],
                Code::MalformedInput,
            ),
            (
                "list_beliefs",
                r#"{"limit":-1}"#,
                vec![key("limit")],
                Code::InvalidNumber,
            ),
            (
                "pending_experiences",
                r#"{"exclude_ids":["00000000-0000-0000-0000-000000000000","bad"]}"#,
                vec![key("exclude_ids"), Segment::Index(1)],
                Code::MalformedInput,
            ),
        ] {
            let request: super::OrderedRequest =
                serde_json::from_str(&format!(r#"{{"params":{{"arguments":{raw}}}}}"#)).unwrap();
            let error = super::admit_ordered(
                name,
                &request.value["params"]["arguments"],
                request.order.arguments(),
            )
            .unwrap_err();
            let fault = &error.downcast_ref::<Refusal>().unwrap().fault;
            assert_eq!(fault.path, path, "{name}");
            assert_eq!(fault.code, code, "{name}");
        }
    }

    #[test]
    fn historical_assessments_are_not_public_review_actions() {
        use mimir_core::validation::Segment::Key;
        for field in [
            "assessments",
            "unresolved_items",
            "extracted_items",
            "candidate_feedback",
            "links",
        ] {
            let mut args = review_args();
            args["review"][field] = json!([]);
            assert_eq!(
                refusal("review_experience", args).path,
                [Key("review".into()), Key(field.into())]
            );
        }
    }

    #[test]
    fn combined_faults_follow_the_public_decoder() {
        use mimir_core::validation::{Code, Segment};
        let k = |s: &str| Segment::Key(s.into());
        let malformed = Code::MalformedInput;
        for (tool, raw, path, code) in [
            (
                "list_beliefs",
                r#"{"project":false,"memory_type":false}"#,
                vec![k("memory_type")],
                malformed,
            ),
            (
                "list_beliefs",
                r#"{"offset":-1}"#,
                vec![k("offset")],
                malformed,
            ),
            (
                "list_beliefs",
                r#"{"offset":-1,"limit":2}"#,
                vec![k("offset")],
                Code::InvalidNumber,
            ),
            (
                "insert_belief",
                r#"{"provenance":{}}"#,
                vec![k("provenance"), k("basis")],
                malformed,
            ),
            (
                "insert_belief",
                r#"{"provenance":{"zz":1,"aa":2}}"#,
                vec![k("provenance"), k("zz")],
                malformed,
            ),
            (
                "insert_belief",
                r#"{"provenance":{"reference":" ","basis":"document"}}"#,
                vec![k("provenance")],
                Code::EmptyText,
            ),
            (
                "insert_belief",
                r#"{"provenance":{"reference":" ref","basis":"document"}}"#,
                vec![k("provenance")],
                malformed,
            ),
            (
                "record_experience",
                r#"{"expected_revision":0,"experience":{"id":null}}"#,
                vec![k("experience"), k("id")],
                Code::UnsupportedCombination,
            ),
            (
                "record_experience",
                r#"{"expected_revision":-1,"experience":{}}"#,
                vec![k("experience"), k("id")],
                malformed,
            ),
            (
                "record_experience",
                r#"{"expected_revision":0,"experience":{"project":"test"}}"#,
                vec![k("experience"), k("problem")],
                malformed,
            ),
            (
                "review_experience",
                r#"{"review":{"feedback":[[]]}}"#,
                vec![k("review"), k("experience_id")],
                malformed,
            ),
            (
                "review_experience",
                r#"{"review":{"experience_id":"41727370-8047-4e99-91dd-7955a1485bf0","experience_revision":1,"reviewer":"reviewer","decision":"confirm","rationale":"reason","feedback":[{"belief_id":"41727370-8047-4e99-91dd-7955a1485bf0","verdict":"support","weight":1},{}]}}"#,
                vec![
                    k("review"),
                    k("feedback"),
                    Segment::Index(1),
                    k("belief_id"),
                ],
                malformed,
            ),
        ] {
            let wire = format!(r#"{{"params":{{"arguments":{raw}}}}}"#);
            let request: super::OrderedRequest = serde_json::from_str(&wire).unwrap();
            let err = super::admit_ordered(
                tool,
                &request.value["params"]["arguments"],
                request.order.arguments(),
            )
            .unwrap_err();
            let fault = &err.downcast_ref::<Refusal>().unwrap().fault;
            assert_eq!(fault.path, path, "{tool} {raw}");
            assert_eq!(fault.code, code, "{tool} {raw}");
        }
    }

    #[test]
    fn admission_uses_the_declared_first_fault_and_code() {
        use mimir_core::validation::{Code, Segment};
        for tool in super::tools_list().as_array().unwrap() {
            let error = super::admit_tool_arguments(
                tool["name"].as_str().unwrap(),
                &json!({"unknown_test_field":1}),
            )
            .unwrap_err();
            assert_eq!(
                error.downcast_ref::<Refusal>().unwrap().fault.path,
                [Segment::Key("unknown_test_field".into())]
            );
        }
        for (tool, args, key, code) in [
            (
                "list_beliefs",
                json!({"limit":0}),
                "limit",
                Code::InvalidNumber,
            ),
            (
                "query_relevant",
                json!({"context":"test","evidence_per_belief":0}),
                "evidence_per_belief",
                Code::InvalidNumber,
            ),
            (
                "query_learning_context",
                json!({"context":"test","project":" \t"}),
                "project",
                Code::EmptyText,
            ),
        ] {
            let error = super::admit_tool_arguments(tool, &args).unwrap_err();
            let fault = &error.downcast_ref::<Refusal>().unwrap().fault;
            assert_eq!(fault.path, [Segment::Key(key.into())]);
            assert_eq!(fault.code, code);
        }
    }

    #[test]
    fn incorrect_fields_are_actionable_and_corrected_requests_are_admitted() {
        for arguments in [
            json!({}),
            json!({"id":12}),
            json!({"id":"invalid"}),
            json!({"id":"11111111-1111-4111-8111-111111111111","guess":true}),
        ] {
            let error = admit_tool_arguments("get_belief", &arguments).unwrap_err();
            let refusal = error
                .downcast_ref::<mimir_core::validation::Refusal>()
                .unwrap();
            assert!(!refusal.fault.path.is_empty());
            assert!(!refusal.fault.message.is_empty());
        }
        assert!(admit_tool_arguments(
            "get_belief",
            &json!({"id":"11111111-1111-4111-8111-111111111111"})
        )
        .is_ok());
        assert!(admit_tool_arguments("pending_experiences", &json!({"limit":0})).is_err());
        assert!(admit_tool_arguments("pending_experiences", &json!({})).is_ok());
        assert!(admit_tool_arguments("pending_experiences", &json!({"limit":1000})).is_ok());
    }
}

// Mimir.McpAnnotations classifies the entire argument space, including
// corrections, provider-backed queries and review candidates.
fn tool_annotations(op: operation::Operation) -> Value {
    use operation::Operation::*;
    enum Effect {
        Observe,
        Append,
        Change,
    }
    let (effect, external) = match op {
        GetBelief
        | ListBeliefs
        | ListPatterns
        | GetContradictions
        | GetEvidence
        | QueryIntervention
        | GetLearningReview
        | LearningCapabilities
        | GetLessonAssessment
        | LessonAssessmentHistory
        | ExplainBelief
        | PendingExperiences
        | GetExperience
        | ExperienceHistory => (Effect::Observe, false),
        QueryRelevant | QueryDocument | QueryLearningContext => (Effect::Observe, true),
        InsertPattern | RecordSupport | RecordCause | RecordContradiction => {
            (Effect::Append, false)
        }
        InsertBelief => (Effect::Append, true),
        LoadDocument | ClearDocument | ReviewExperience => (Effect::Change, true),
        DeleteBelief | DeleteProject | DeletePattern | RecordDefeat | DecayAll
        | SweepExpiredDefeated | AddEvidence | PropagateFrom | RecordExperience => {
            (Effect::Change, false)
        }
    };
    json!({
        "readOnlyHint": matches!(effect, Effect::Observe),
        "destructiveHint": matches!(effect, Effect::Change),
        "idempotentHint": matches!(effect, Effect::Observe),
        "openWorldHint": external,
    })
}

fn tools_list() -> Value {
    let mut tools = json!([
        {
            "name": "insert_belief",
            "description": "Add a belief from an independent user instruction or document. Select a supporting indexed passage with query_document and supply its existing id as supporting_passage_id. Mimir prepares the embedding first, then saves the belief, vector and source together. A failure saves no belief and asks for correction or a user decision. The source reference does not change the supplied probability. Incident-derived conclusions must use record_experience and review_experience candidates.",
            "inputSchema": {
                "type": "object",
                "additionalProperties": false,
                "properties": {
                    "content":     { "type": "string" },
                    "supporting_passage_id": { "type": "string", "format": "uuid", "description": "Existing id of the supporting indexed document passage returned by query_document. Select actual support; similarity alone is not evidence. If none is available, ask the user instead of inventing an id." },
                    "probability": { "type": "number", "minimum": 0.0, "maximum": 1.0 },
                    "confidence":  { "type": "number", "minimum": 0.0, "maximum": 1.0 },
                    "project":     { "type": "string", "description": "Optional project scope. Beliefs in a project can be bulk-deleted with delete_project when the project is done." },
                    "memory_type": { "type": "string", "enum": ["fact", "experiential", "working"], "description": "Functional memory type. 'fact' (default): declarative knowledge that decays over time absent reinforcement. 'experiential': a hard-won working lesson (gotcha, corrected approach) — exempt from time-decay, since its truth doesn't erode with elapsed time. 'working': task-local scratch memory, excluded from cross-session query_relevant retrieval." },
                    "provenance": { "type": "object", "additionalProperties": false, "properties": { "basis": {"type":"string","enum":["user_instruction","document"]}, "reference": {"type":"string","minLength":1} }, "required": ["basis","reference"], "description": "Identify the independent source. Do not use this tool for a conclusion derived from an experience." }
                },
                "required": ["content", "probability", "confidence", "provenance", "supporting_passage_id"]
            }
        },
        {
            "name": "delete_belief",
            "description": "Delete a belief and all its edges by ID. Returns {\"deleted\": true} if found, {\"deleted\": false} if not found.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "id": { "type": "string" }
                },
                "required": ["id"]
            }
        },
        {
            "name": "delete_project",
            "description": "Delete all beliefs tagged with a project name, along with their edges. Use this to forget project-specific knowledge when a project is complete.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project": { "type": "string" }
                },
                "required": ["project"]
            }
        },
        {
            "name": "delete_pattern",
            "description": "Delete a pattern and all its edges by ID. Returns {\"deleted\": true} if found, {\"deleted\": false} if not found.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "id": { "type": "string" }
                },
                "required": ["id"]
            }
        },
        {
            "name": "insert_pattern",
            "description": "Add a new pattern to the graph.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "situation":    { "type": "string" },
                    "approach":     { "type": "string" },
                    "success_rate": { "type": "number", "minimum": 0.0, "maximum": 1.0 },
                    "project": { "type": "string" }
                },
                "required": ["situation", "approach", "success_rate"]
            }
        },
        {
            "name": "record_support",
            "description": "Add a SUPPORTS edge from one belief to another.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "from_id": { "type": "string" },
                    "to_id":   { "type": "string" },
                    "weight":  { "type": "number", "minimum": 0.0, "maximum": 1.0 }
                },
                "required": ["from_id", "to_id", "weight"]
            }
        },
        {
            "name": "record_cause",
            "description": "Add a CAUSES edge from one belief to another (from_id causes to_id). Causal edges are what query_intervention traverses for counterfactual do(...) queries; unlike record_defeat this does NOT trigger propagation.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "from_id": { "type": "string" },
                    "to_id":   { "type": "string" },
                    "weight":  { "type": "number", "minimum": 0.0, "maximum": 1.0 }
                },
                "required": ["from_id", "to_id", "weight"]
            }
        },
        {
            "name": "record_defeat",
            "description": "Add a DEFEATS edge and trigger defeat propagation cascade.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "from_id": { "type": "string" },
                    "to_id":   { "type": "string" },
                    "weight":  { "type": "number", "minimum": 0.0, "maximum": 1.0 }
                },
                "required": ["from_id", "to_id", "weight"]
            }
        },
        {
            "name": "record_contradiction",
            "description": "Add a bidirectional CONTRADICTS relationship between two beliefs.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "id_a":   { "type": "string" },
                    "id_b":   { "type": "string" },
                    "weight": { "type": "number", "minimum": 0.0, "maximum": 1.0, "default": 1.0 }
                },
                "required": ["id_a", "id_b"]
            }
        },
        {
            "name": "get_belief",
            "description": "Get a belief by ID.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "id": { "type": "string" }
                },
                "required": ["id"]
            }
        },
        {
            "name": "list_beliefs",
            "description": "List beliefs. If project is given, restricts to that project's beliefs plus untagged (global) beliefs; omit to list everything. Use limit and offset for bounded, oldest-first pages; without limit the legacy full array is returned.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project": { "type": "string", "description": "Restrict to this project's beliefs plus untagged (global) beliefs. Omit to list everything." },
                    "memory_type": { "type": "string", "enum": ["fact", "experiential", "working"], "description": "Restrict to this memory type. Useful for orphan cleanup of leftover Working beliefs from an interrupted prior session — NOT a substitute for tracking the IDs of Working beliefs your own session wrote, since this filter has no session-identity concept and cannot distinguish your in-flight Working beliefs from a concurrent session's on a shared DB." },
                    "limit": { "type": "integer", "minimum": 1, "description": "Optional positive page size. Omit it for all matching beliefs. When present, the result contains beliefs, total, offset, and next_offset." },
                    "offset": { "type": "integer", "minimum": 0, "default": 0, "description": "Zero-based position in the filtered, oldest-first result. Requires limit; use next_offset from the previous page." }
                }
            }
        },
        {
            "name": "list_patterns",
            "description": "List patterns. If project is given, restricts to that project's patterns plus untagged (global) patterns; omit to list everything.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project": { "type": "string", "description": "Restrict to this project's patterns plus untagged (global) patterns. Omit to list everything." }
                }
            }
        },
        {
            "name": "get_contradictions",
            "description": "Find all actively contradicting belief pairs. If project is given, restricts to pairs where both beliefs are visible in that project's scope (tagged with project or untagged).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project": { "type": "string", "description": "Only consider pairs where both beliefs are tagged with this project or untagged (global). Omit to consider every pair." }
                }
            }
        },
        {
            "name": "decay_all",
            "description": "Apply time decay to beliefs and return count of updated beliefs. If project is given, restricts the sweep to that project's beliefs plus untagged (global) beliefs.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "decay_factor": { "type": "number", "minimum": 0.0, "maximum": 1.0, "default": 0.99 },
                    "project": { "type": "string", "description": "Restrict the decay sweep to this project's beliefs plus untagged (global) beliefs. Omit to decay everything." }
                }
            }
        },
        {
            "name": "sweep_expired_defeated",
            "description": "Delete defeated beliefs whose grace period has elapsed (attenuated deletion — a defeated belief is deleted only once its probability has decayed below prob_threshold AND the user's configured [retirement].grace_hours have passed since it was last defeated, giving a wrong record_defeat call time to be caught and reversed first). The grace period is configuration-owned and cannot be overridden per call; when it is unset the sweep refuses and deletes nothing. Returns count of beliefs deleted. If project is given, restricts the sweep to that project's beliefs plus untagged (global) beliefs.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "prob_threshold": { "type": "number", "minimum": 0.0, "maximum": 1.0, "description": "Probability below which a defeated belief becomes eligible for deletion." },
                    "project": { "type": "string", "description": "Restrict the sweep to this project's beliefs plus untagged (global) beliefs. Omit to sweep everything." }
                },
                "required": ["prob_threshold"]
            }
        },
        {
            "name": "query_relevant",
            "description": "Hybrid retrieval: text match + graph-proximity expansion, ordered by probability. Set include_evidence=true to also return, per belief, the document passages that ground it (with weights). If project is given, restricts the candidate pool to that project's beliefs plus untagged (global) beliefs.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "context":          { "type": "string" },
                    "limit":            { "type": "integer", "minimum": 1, "description": "Optional positive result count. Omit for all matching beliefs; zero is invalid." },
                    "include_evidence":   { "type": "boolean", "default": false },
                    "evidence_per_belief":{ "type": "integer", "minimum": 1, "description": "Optional positive count of grounding passages per belief. Omit for all passages grounding each belief; zero is invalid." },
                    "project":          { "type": "string", "description": "Restrict the candidate pool to this project's beliefs plus untagged (global) beliefs. Omit to search everything." },
                    "prefer_type":      { "type": "string", "enum": ["fact", "experiential", "working"], "description": "Nudge ranking toward this memory type — a soft preference (same weight class as the probability prior), never strong enough to lift an off-topic belief of the preferred type over a real semantic match. Omit for type-neutral ranking." }
                },
                "required": ["context"]
            }
        },
        {
            "name": "add_evidence",
            "description": "Record a document passage as evidence for a belief. Positive weight recalculates the belief and its inference dependents. Zero weight records the source without changing belief values. Get chunk_id from query_document results.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "belief_id": { "type": "string" },
                    "chunk_id":  { "type": "string" },
                    "weight":    { "type": "number", "minimum": 0.0, "maximum": 1.0, "default": 1.0 }
                },
                "required": ["belief_id", "chunk_id"]
            }
        },
        {
            "name": "get_evidence",
            "description": "Return the document passages grounding a belief (its GROUNDS edges), strongest first.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "belief_id": { "type": "string" }
                },
                "required": ["belief_id"]
            }
        },
        {
            "name": "propagate_from",
            "description": "Run defeat propagation from a seed belief ID.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "id": { "type": "string" }
                },
                "required": ["id"]
            }
        },
        {
            "name": "query_intervention",
            "description": "Counterfactual query P(downstream | do(target = value)). Severs the target's incoming edges and propagates along CAUSES edges only. READ-ONLY: returns projected probabilities for causal descendants; does NOT modify the graph. Use for 'if I change X, what downstream is affected?' — distinct from query_relevant (evidential association) and propagate_from (which mutates).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "id":    { "type": "string" },
                    "value": { "type": "number", "minimum": 0.0, "maximum": 1.0 }
                },
                "required": ["id", "value"]
            }
        },
        {
            "name": "load_document",
            "description": "Parse a markdown file into heading-bounded chunks, embed each chunk, and index them for semantic search. Replaces existing chunks for the same path on reload. Requires [embeddings] in config.toml.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path":    { "type": "string", "description": "Absolute or repo-relative path to the markdown file." },
                    "project": { "type": "string", "description": "Optional project tag. Chunks tagged with a project can be bulk-deleted via delete_project." }
                },
                "required": ["path"]
            }
        },
        {
            "name": "query_document",
            "description": "Search indexed document passages by cosine similarity. An empty list means the search ran and found no eligible passages. If semantic search is unavailable, the reply explains why and how to retry.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "context": { "type": "string", "description": "Query text to embed and search." },
                    "project": { "type": "string", "description": "Restrict search to chunks tagged with this project." },
                    "limit":   { "type": "integer", "minimum": 1, "description": "Optional positive result count. Omit for all matching passages; zero is invalid. Results larger than 1 MiB are refused with guidance to narrow the search." }
                },
                "required": ["context"]
            }
        },
        {
            "name": "clear_document",
            "description": "Remove all chunks and embeddings for a given document path. Returns {\"cleared\": N}. No-op if the path was never loaded.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string" }
                },
                "required": ["path"]
            }
        }
    ]);
    tools.as_array_mut().unwrap().extend(learning::tools());
    for tool in tools.as_array_mut().unwrap() {
        let op = operation::Operation::parse(tool["name"].as_str().unwrap())
            .expect("every advertised tool must be registered");
        tool["annotations"] = tool_annotations(op);
        tool["inputSchema"]["additionalProperties"] = json!(false);
    }
    tools
}

// ---------------------------------------------------------------------------
// Tool dispatch
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct UnknownTool(String);

impl std::fmt::Display for UnknownTool {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Tool '{}' is not available", self.0)
    }
}

impl std::error::Error for UnknownTool {}

#[cfg(test)]
fn admit_tool_arguments(name: &str, args: &Value) -> Result<()> {
    admit_ordered(name, args, None)
}

// PublicRequest.decode evaluates each field completely before the next.
// Single-field operations already have a unique order.
fn decoder_fields(name: &str) -> &'static [&'static str] {
    match name {
        "insert_belief" => &[
            "provenance",
            "supporting_passage_id",
            "content",
            "probability",
            "confidence",
            "memory_type",
            "project",
        ],
        "insert_pattern" => &["situation", "approach", "success_rate", "project"],
        "record_support" => &["from_id", "to_id", "weight"],
        "record_cause" => &["from_id", "to_id", "weight"],
        "record_defeat" => &["from_id", "to_id", "weight"],
        "record_contradiction" => &["id_a", "id_b", "weight"],
        "list_beliefs" => &["memory_type", "project", "limit", "offset"],
        "decay_all" => &["project", "decay_factor"],
        "sweep_expired_defeated" => &["project", "prob_threshold"],
        "query_relevant" => &[
            "context",
            "prefer_type",
            "project",
            "limit",
            "include_evidence",
            "evidence_per_belief",
        ],
        "add_evidence" => &["belief_id", "chunk_id", "weight"],
        "query_intervention" => &["id", "value"],
        "load_document" => &["path", "project"],
        "query_document" => &["context", "project", "limit"],
        "get_lesson_assessment" => &["project", "belief_id", "scope", "rubric"],
        "lesson_assessment_history" => {
            &["project", "belief_id", "scope", "rubric", "offset", "limit"]
        }
        "explain_belief" => &["id", "offset", "limit"],
        "record_experience" => &["expected_revision", "experience"],
        "pending_experiences" => &["project", "limit", "exclude_ids"],
        "review_experience" => &["review", "expected_review_revision"],
        "query_learning_context" => &["context", "project", "limit"],
        _ => &[],
    }
}

fn admit_ordered(name: &str, args: &Value, order: Option<&FieldOrder>) -> Result<()> {
    use mimir_core::validation::{Code, Refusal, Segment};
    let reject = |field: &str, explanation: String| {
        Refusal::invalid(
            Code::MalformedInput,
            vec![Segment::Key(field.into())],
            explanation,
        )
    };
    let advertised = tools_list();
    let tool = advertised
        .as_array()
        .expect("advertised tools form an array")
        .iter()
        .find(|tool| tool["name"] == name)
        .ok_or_else(|| UnknownTool(name.into()))?;
    let object = args.as_object().ok_or_else(|| {
        reject(
            "arguments",
            "Arguments must be a JSON object containing the tool's named fields.".into(),
        )
    })?;
    let schema = &tool["inputSchema"];
    let properties = schema["properties"]
        .as_object()
        .expect("advertised tool properties are objects");
    let unknown = order
        .into_iter()
        .flat_map(|o| &o.keys)
        .find(|key| !properties.contains_key(*key))
        .or_else(|| object.keys().find(|key| !properties.contains_key(*key)));
    if let Some(field) = unknown {
        return Err(reject(field, format!("Unknown field '{field}' for '{name}'. Remove it or use a field advertised by tools/list.")).into());
    }
    use mimir_core::learning::Review;
    let checked = |field: &str, result: Result<()>| {
        result.map_err(|error| {
            if error.is::<Refusal>() {
                error
            } else {
                reject(field, format!("Correct {field}. {error}")).into()
            }
        })
    };
    let required = schema["required"].as_array();
    let fields = decoder_fields(name);
    let singleton = properties
        .keys()
        .map(String::as_str)
        .filter(|_| fields.is_empty());
    for field in fields.iter().copied().chain(singleton) {
        let Some(value) = object.get(field) else {
            if required.is_some_and(|keys| keys.iter().any(|key| key == field)) {
                return Err(reject(field, "required field is missing".into()).into());
            }
            continue;
        };
        if name == "list_beliefs" && field == "offset" && !object.contains_key("limit") {
            return Err(reject("offset", "offset requires limit".into()).into());
        }
        let property = &properties[field];
        let matches = |kind: &str| match kind {
            "string" => value.is_string(),
            "number" => value.is_number(),
            "integer" => value.is_i64() || value.is_u64(),
            "boolean" => value.is_boolean(),
            "object" => value.is_object(),
            "array" => value.is_array(),
            "null" => value.is_null(),
            _ => true,
        };
        let valid = match &property["type"] {
            Value::String(kind) => matches(kind),
            Value::Array(kinds) => kinds.iter().filter_map(Value::as_str).any(matches),
            _ => true,
        };
        if !valid {
            return Err(reject(field, format!("Field '{field}' has the wrong type; expected {}. Correct this field and resubmit.", property["type"])).into());
        }
        if matches!(
            field,
            "id" | "from_id"
                | "to_id"
                | "id_a"
                | "id_b"
                | "belief_id"
                | "chunk_id"
                | "pattern_id"
                | "supporting_passage_id"
        ) {
            if let Some(text) = value.as_str() {
                if uuid::Uuid::parse_str(text).is_err() {
                    return Err(reject(field, format!("Field '{field}' must contain the stored record's UUID. Read the record identity and resubmit; do not invent a numeric ID.")).into());
                }
            }
        }
        if name == "query_learning_context" && field == "project" {
            mimir_core::learning::validate_context_project(
                value.as_str().expect("checked string"),
            )?;
        }
        if matches!(field, "limit" | "evidence_per_belief" | "offset")
            && value.as_i64().is_some_and(|v| v < 0)
        {
            return Err(Refusal::invalid(
                Code::InvalidNumber,
                vec![Segment::Key(field.into())],
                "unsigned field cannot be negative",
            )
            .into());
        }
        if matches!(field, "limit" | "evidence_per_belief") && value.as_u64() == Some(0) {
            return Err(Refusal::invalid(
                Code::InvalidNumber,
                vec![Segment::Key(field.to_owned())],
                "limit must be greater than zero",
            )
            .into());
        }
        if matches!(field, "expected_revision" | "expected_review_revision") {
            let revision = value.as_i64().ok_or_else(|| {
                Refusal::invalid(
                    Code::InvalidNumber,
                    vec![Segment::Key(field.into())],
                    "integer exceeds field range",
                )
            })?;
            // An experience update still needs its identity decoded before
            // checking room to advance. A review has already been decoded.
            if field == "expected_review_revision" && !(0..i64::MAX).contains(&revision) {
                return Err(Refusal::invalid(
                    Code::InvalidNumber, vec![Segment::Key(field.into())],
                    "Supply a nonnegative review revision with room to advance. Read it with get_learning_review.",
                ).into());
            }
            continue;
        }
        if let Some(number) = value.as_f64() {
            if property["minimum"]
                .as_f64()
                .is_some_and(|minimum| number < minimum)
                || property["maximum"]
                    .as_f64()
                    .is_some_and(|maximum| number > maximum)
            {
                if matches!(field, "weight" | "success_rate") {
                    return Err(Refusal::invalid(
                        Code::InvalidNumber,
                        vec![Segment::Key(field.into())],
                        format!("{field} must be between 0 and 1"),
                    )
                    .into());
                }
                return Err(reject(field, format!("Field '{field}' is outside its documented numeric domain. Choose a value admitted by the tool schema and resubmit.")).into());
            }
        }
        if let Some(choices) = property["enum"].as_array() {
            if !choices.contains(value) {
                return Err(reject(field, format!("Field '{field}' must be one of {}. Select the intended value and resubmit.", property["enum"])).into());
            }
        }
        if matches!(field, "limit" | "evidence_per_belief")
            && value.as_u64().is_none_or(|count| count == 0)
        {
            return Err(reject(field, format!("Field '{field}' must be a positive integer when supplied. Omit it to request all results; zero is invalid.")).into());
        }
        match (name, field) {
            ("pending_experiences", "exclude_ids") => {
                for (index, item) in value.as_array().expect("checked array").iter().enumerate() {
                    if item
                        .as_str()
                        .and_then(|text| uuid::Uuid::parse_str(text).ok())
                        .is_none()
                    {
                        return Err(Refusal::invalid(
                            Code::MalformedInput,
                            vec![Segment::Key(field.into()), Segment::Index(index)],
                            "Supply the stored experience UUID at this position.",
                        )
                        .into());
                    }
                }
            }
            ("review_experience", "review") => {
                learning::decode_record(
                    field,
                    property,
                    value,
                    order.and_then(|o| o.field(field)),
                    args["expected_revision"] == 0,
                )?;
            }
            ("record_experience", "experience") => {
                learning::decode_record(
                    field,
                    property,
                    value,
                    order.and_then(|o| o.field(field)),
                    args["expected_revision"] == 0,
                )?;
                let mut raw = args["experience"].clone();
                raw.as_object_mut().unwrap().remove("id");
                let proposal: mimir_core::proposal::Proposal =
                    serde_json::from_value(raw).map_err(|e| reject("experience", e.to_string()))?;
                checked("experience", proposal.into_experience(()).map(|_| ()))?;
                if args["expected_revision"] != 0
                    && !args["expected_revision"]
                        .as_i64()
                        .is_some_and(|n| (1..i64::MAX).contains(&n))
                {
                    return Err(Refusal::invalid(
                            Code::InvalidNumber, vec![Segment::Key("expected_revision".into())],
                            "A correction requires the current positive revision with room to advance. Read it with get_experience.",
                        )
                        .into());
                }
            }
            ("insert_belief", "provenance") => {
                learning::decode_record(
                    field,
                    property,
                    value,
                    order.and_then(|o| o.field(field)),
                    false,
                )?;
                let origin: IndependentProvenance =
                    serde_json::from_value(args["provenance"].clone())
                        .map_err(|e| reject("provenance", e.to_string()))?;
                if origin.reference.trim().is_empty() {
                    return Err(Refusal::invalid(
                        Code::EmptyText,
                        vec![Segment::Key(field.into())],
                        "Supply a nonblank provenance reference.",
                    )
                    .into());
                }
                checked("provenance", origin.validate())?;
            }
            _ => {}
        }
    }
    // PublicRequest.admitReview checks content only after both
    // arguments have decoded and the revision can advance.
    if name == "review_experience" {
        let review: Review = serde_json::from_value(args["review"].clone())
            .map_err(|e| reject("review", e.to_string()))?;
        checked("review", review.validate())?;
        checked("review", review.check_action())?;
    }
    Ok(())
}

#[cfg(test)]
async fn handle_tool_call(svc: &MimirService, name: &str, args: &Value) -> Result<Value> {
    admit_tool_arguments(name, args)?;
    dispatch_admitted(svc, name, args).await
}

#[cfg(test)]
async fn judge_call(svc: &MimirService, args: &Value) -> Result<Value> {
    admit_tool_arguments("review_experience", args)?;
    learning::call_in_session(svc, "review_experience", args, true).await
}

async fn dispatch_admitted(svc: &MimirService, name: &str, args: &Value) -> Result<Value> {
    use operation::Operation::*;
    let operation = operation::Operation::parse(name)
        .ok_or_else(|| anyhow::anyhow!("Tool '{name}' has no registered operation"))?;
    match operation {
        ExplainBelief
        | RecordExperience
        | ReviewExperience
        | GetLearningReview
        | GetExperience
        | ExperienceHistory
        | PendingExperiences
        | QueryLearningContext
        | LearningCapabilities
        | GetLessonAssessment
        | LessonAssessmentHistory => learning::call(svc, operation.wire(), args).await,
        InsertBelief => {
            let provenance: IndependentProvenance = serde_json::from_value(
                args.get("provenance")
                    .ok_or_else(|| anyhow::anyhow!("missing 'provenance'"))?
                    .clone(),
            )?;
            provenance.validate()?;
            let content = args["content"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'content'"))?;
            let probability = args["probability"]
                .as_f64()
                .ok_or_else(|| anyhow::anyhow!("missing 'probability'"))?;
            let confidence = args["confidence"]
                .as_f64()
                .ok_or_else(|| anyhow::anyhow!("missing 'confidence'"))?;
            let memory_type = match args["memory_type"].as_str() {
                Some(s) => s
                    .parse::<MemoryType>()
                    .map_err(|e| anyhow::anyhow!("invalid 'memory_type': {e}"))?,
                None => MemoryType::default(),
            };
            let draft = match args["project"].as_str() {
                Some(project) => {
                    Belief::new_in_project(content.into(), probability, confidence, project.into())?
                }
                None => Belief::new(content.into(), probability, confidence)?,
            }
            .with_memory_type(memory_type);
            let passage = uuid::Uuid::parse_str(
                args["supporting_passage_id"]
                    .as_str()
                    .ok_or_else(|| anyhow::anyhow!("missing 'supporting_passage_id'"))?,
            )?;
            let belief = svc
                .publish_supported_belief(draft, Some(&provenance), passage)
                .await?;
            Ok(serde_json::to_value(&belief)?)
        }

        DeleteBelief => {
            let id_str = args["id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'id'"))?;
            let id = uuid::Uuid::parse_str(id_str)?;
            let deleted = svc.delete_belief(id).await?;
            Ok(json!({ "deleted": deleted }))
        }

        DeleteProject => {
            let project = args["project"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'project'"))?;
            let count = svc.delete_project(project).await?;
            Ok(json!({ "deleted": count }))
        }

        DeletePattern => {
            let id_str = args["id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'id'"))?;
            let id = uuid::Uuid::parse_str(id_str)?;
            let deleted = svc.delete_pattern(id).await?;
            Ok(json!({ "deleted": deleted }))
        }

        InsertPattern => {
            let situation = args["situation"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'situation'"))?;
            let approach = args["approach"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'approach'"))?;
            let success_rate = args["success_rate"]
                .as_f64()
                .ok_or_else(|| anyhow::anyhow!("missing 'success_rate'"))?;
            let pattern = svc
                .add_pattern_in_project(
                    situation,
                    approach,
                    success_rate,
                    args.get("project")
                        .map(|v| {
                            v.as_str()
                                .ok_or_else(|| anyhow::anyhow!("project must be a string"))
                        })
                        .transpose()?,
                )
                .await?;
            Ok(serde_json::to_value(&pattern)?)
        }

        RecordSupport => {
            let from_str = args["from_id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'from_id'"))?;
            let to_str = args["to_id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'to_id'"))?;
            let weight = args["weight"]
                .as_f64()
                .ok_or_else(|| anyhow::anyhow!("missing 'weight'"))?;

            let from_id = uuid::Uuid::parse_str(from_str)?;
            let to_id = uuid::Uuid::parse_str(to_str)?;
            svc.add_edge(from_id, to_id, EdgeType::Supports, weight)
                .await?;
            Ok(json!({ "ok": true }))
        }

        RecordCause => {
            let from_str = args["from_id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'from_id'"))?;
            let to_str = args["to_id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'to_id'"))?;
            let weight = args["weight"]
                .as_f64()
                .ok_or_else(|| anyhow::anyhow!("missing 'weight'"))?;

            let from_id = uuid::Uuid::parse_str(from_str)?;
            let to_id = uuid::Uuid::parse_str(to_str)?;
            svc.add_edge(from_id, to_id, EdgeType::Causes, weight)
                .await?;
            Ok(json!({ "ok": true }))
        }

        RecordDefeat => {
            let from_str = args["from_id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'from_id'"))?;
            let to_str = args["to_id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'to_id'"))?;
            let weight = args["weight"]
                .as_f64()
                .ok_or_else(|| anyhow::anyhow!("missing 'weight'"))?;

            let from_id = uuid::Uuid::parse_str(from_str)?;
            let to_id = uuid::Uuid::parse_str(to_str)?;
            // Propagation happens automatically inside add_edge for EdgeType::Defeats
            svc.add_edge(from_id, to_id, EdgeType::Defeats, weight)
                .await?;
            Ok(json!({ "ok": true }))
        }

        RecordContradiction => {
            let id_a_str = args["id_a"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'id_a'"))?;
            let id_b_str = args["id_b"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'id_b'"))?;
            let weight = args["weight"].as_f64().unwrap_or(1.0);

            let id_a = uuid::Uuid::parse_str(id_a_str)?;
            let id_b = uuid::Uuid::parse_str(id_b_str)?;
            svc.add_edge(id_a, id_b, EdgeType::Contradicts, weight)
                .await?;
            Ok(json!({ "ok": true }))
        }

        GetBelief => {
            let id_str = args["id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'id'"))?;
            let id = uuid::Uuid::parse_str(id_str)?;
            let belief = svc.get_belief(id).await?;
            Ok(serde_json::to_value(&belief)?)
        }

        ListBeliefs => {
            let project = args["project"].as_str();
            let memory_type = match args["memory_type"].as_str() {
                Some(s) => Some(
                    s.parse::<MemoryType>()
                        .map_err(|e| anyhow::anyhow!("invalid 'memory_type': {e}"))?,
                ),
                None => None,
            };
            match args.get("limit") {
                None => {
                    if args.get("offset").is_some() {
                        anyhow::bail!("'offset' requires 'limit'");
                    }
                    Ok(serde_json::to_value(
                        svc.list_beliefs_filtered(project, memory_type).await?,
                    )?)
                }
                Some(raw_limit) => {
                    let limit = raw_limit
                        .as_u64()
                        .and_then(|count| usize::try_from(count).ok())
                        .filter(|count| *count > 0)
                        .ok_or_else(|| anyhow::anyhow!("'limit' must be a positive integer when supplied; omit it to request all beliefs"))?;
                    let offset = match args.get("offset") {
                        None => 0,
                        Some(raw_offset) => raw_offset
                            .as_u64()
                            .and_then(|n| usize::try_from(n).ok())
                            .ok_or_else(|| {
                                anyhow::anyhow!("'offset' must be a nonnegative integer")
                            })?,
                    };
                    svc.list_beliefs_page(project, memory_type, limit, offset)
                        .await
                }
            }
        }

        ListPatterns => {
            let project = args["project"].as_str();
            let patterns = svc.list_patterns(project).await?;
            Ok(serde_json::to_value(&patterns)?)
        }

        GetContradictions => {
            let project = args["project"].as_str();
            let pairs = svc.get_contradictions(project).await?;
            let result: Vec<Value> = pairs
                .into_iter()
                .map(|(a, b)| json!([a.to_string(), b.to_string()]))
                .collect();
            Ok(json!(result))
        }

        DecayAll => {
            let decay_factor = args["decay_factor"].as_f64();
            let project = args["project"].as_str();
            let count = svc.decay_beliefs(decay_factor, project).await?;
            Ok(json!({ "decayed": count }))
        }

        SweepExpiredDefeated => {
            // prob_threshold is required by admission; the grace period is the
            // user's configuration, never a per-call argument.
            let prob_threshold = args["prob_threshold"]
                .as_f64()
                .ok_or_else(|| anyhow::anyhow!("missing 'prob_threshold'"))?;
            let project = args["project"].as_str();
            let count = svc.sweep_expired_defeated(prob_threshold, project).await?;
            Ok(json!({ "deleted": count }))
        }

        QueryRelevant => {
            let query = args["context"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'context'"))?;
            // Omitted limit selects all matches; admission rejects an explicit zero.
            let limit = args["limit"]
                .as_u64()
                .map(usize::try_from)
                .transpose()?
                .unwrap_or_default();
            let include_evidence = args["include_evidence"].as_bool().unwrap_or(false);
            let project = args["project"].as_str();
            let prefer_type = args["prefer_type"]
                .as_str()
                .map(|s| s.parse::<mimir_core::graph::MemoryType>())
                .transpose()?;
            if !include_evidence {
                let report = svc
                    .query_relevant(query, limit, project, prefer_type)
                    .await?;
                return Ok(serde_json::to_value(&report)?);
            }
            // Omitted evidence_per_belief selects all grounding passages.
            let per = args["evidence_per_belief"]
                .as_u64()
                .map(usize::try_from)
                .transpose()?;
            let report = svc
                .query_relevant_grounded(query, limit, per, project, prefer_type)
                .await?;
            let beliefs: Vec<Value> = report
                .beliefs
                .into_iter()
                .map(|gb| {
                    let mut belief_json = serde_json::to_value(&gb.belief).unwrap_or(json!({}));
                    let evidence: Vec<Value> = gb
                        .evidence
                        .into_iter()
                        .map(|e| {
                            json!({
                                "chunk_id":      e.chunk_id.to_string(),
                                "document_path": e.document_path,
                                "section_path":  e.section_path,
                                "snippet":       e.snippet,
                                "weight":        e.weight,
                            })
                        })
                        .collect();
                    if let Value::Object(ref mut map) = belief_json {
                        map.insert("evidence".to_string(), json!(evidence));
                    }
                    belief_json
                })
                .collect();
            Ok(json!({
                "context": report.context,
                "beliefs": beliefs,
                "semantic_search": report.semantic_search,
            }))
        }

        AddEvidence => {
            let belief_str = args["belief_id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'belief_id'"))?;
            let chunk_str = args["chunk_id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'chunk_id'"))?;
            let weight = args["weight"].as_f64().unwrap_or(1.0);
            let belief_id = uuid::Uuid::parse_str(belief_str)?;
            let chunk_id = uuid::Uuid::parse_str(chunk_str)?;
            svc.add_evidence(belief_id, chunk_id, weight).await?;
            Ok(json!({ "ok": true }))
        }

        GetEvidence => {
            let belief_str = args["belief_id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'belief_id'"))?;
            let belief_id = uuid::Uuid::parse_str(belief_str)?;
            let grounded = svc.evidence_for_belief(belief_id, None).await?;
            let result: Vec<Value> = grounded
                .into_iter()
                .map(|e| {
                    json!({
                        "chunk_id":      e.chunk_id.to_string(),
                        "document_path": e.document_path,
                        "section_path":  e.section_path,
                        "snippet":       e.snippet,
                        "weight":        e.weight,
                    })
                })
                .collect();
            Ok(json!(result))
        }

        PropagateFrom => {
            let id_str = args["id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'id'"))?;
            let id = uuid::Uuid::parse_str(id_str)?;
            let updates = svc.propagate_from(id).await?;
            let result: Vec<Value> = updates
                .into_iter()
                .map(
                    |(uid, prob)| json!({ "id": uid.to_string(), "new_probability": prob.value() }),
                )
                .collect();
            Ok(json!(result))
        }

        QueryIntervention => {
            let id_str = args["id"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'id'"))?;
            let value = args["value"]
                .as_f64()
                .ok_or_else(|| anyhow::anyhow!("missing 'value'"))?;
            let id = uuid::Uuid::parse_str(id_str)?;
            let updates = svc.query_intervention(id, value).await?;
            let result: Vec<Value> = updates
                .into_iter()
                .map(|(uid, prob)| {
                    json!({ "id": uid.to_string(), "projected_probability": prob.value() })
                })
                .collect();
            Ok(json!(result))
        }

        LoadDocument => {
            let path = args["path"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'path'"))?;
            let project = args["project"].as_str();
            let count = svc.load_document(path, project).await?;
            Ok(json!({ "loaded": count }))
        }

        QueryDocument => {
            let context = args["context"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'context'"))?;
            let project = args["project"].as_str();
            let limit = args["limit"].as_u64().map(usize::try_from).transpose()?;
            let results = svc.query_document(context, project, limit).await?;
            Ok(serde_json::to_value(&results)?)
        }

        ClearDocument => {
            let path = args["path"]
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("missing 'path'"))?;
            let count = svc.clear_document(path).await?;
            Ok(json!({ "cleared": count }))
        }
    }
}

// ---------------------------------------------------------------------------
// Main loop
// ---------------------------------------------------------------------------

#[tokio::main]
async fn main() -> Result<()> {
    if mimir_core::embed::local_worker_entrypoint().await? {
        return Ok(());
    }
    // Mimir.Startup: only an empty invocation may load configuration or connect.
    // Keep OS strings intact so invalid Unicode is a usage error, not a panic.
    const USAGE: &str = "Usage: mimir-mcp [--help | --version]";
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    match args.as_slice() {
        [] => {}
        [arg] if arg == "--help" || arg == "-h" => {
            println!(
                "Mimir MCP server over stdio\n\n{USAGE}\n\nOptions:\n  -h, --help     Print help\n  -V, --version  Print version\n\nRun without arguments to start the server.\nConfiguration: MIMIR_CONFIG or ~/.config/mimir/config.toml"
            );
            return Ok(());
        }
        [arg] if arg == "--version" || arg == "-V" => {
            println!("mimir-mcp {}", env!("CARGO_PKG_VERSION"));
            return Ok(());
        }
        _ => {
            eprintln!(
                "error: unexpected arguments\n\n{USAGE}\n\nFor more information, try '--help'."
            );
            std::process::exit(2);
        }
    }

    let (cfg, operations) = match Config::load_with_operations(&Config::config_path()) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
    };
    if let Err(error) = operations.logging.prepare() {
        eprintln!("Operational logging unavailable; MCP remains available: {error:#}");
    }
    let logging = operations.logging.clone();
    tracing_subscriber::fmt()
        .with_ansi(false)
        .with_writer(move || mimir_core::operations::LogWriter::new(logging.clone()))
        .with_env_filter(
            tracing_subscriber::EnvFilter::from_default_env()
                .add_directive(tracing::Level::WARN.into()),
        )
        .init();

    let connections = mimir_core::db::ConnectionTasks::default();
    let result = serve(&cfg, &connections).await;
    let _released = connections.release().await;
    result
}

async fn serve(cfg: &Config, connections: &mimir_core::db::ConnectionTasks) -> Result<()> {
    let mut stdout = tokio::io::stdout();
    let channel = transport::ReplyChannel::stdout()?;
    let mut server = protocol::Server::new(cfg, connections, &channel);
    loop {
        let line = tokio::select! {
            line = server.requests.next() => match line? { Some(line) => line, None => break },
            closed = channel.closed() => {
                if let Err(error) = closed { tracing::warn!(%error, "Reply channel failed"); }
                break;
            }
        };
        if line.iter().all(u8::is_ascii_whitespace) {
            continue;
        }
        let response = match serde_json::from_slice::<OrderedRequest>(&line) {
            Ok(raw) => match server.frame(raw).await? {
                protocol::Frame::Closed => break,
                protocol::Frame::Silent => continue,
                protocol::Frame::Send(value) => value,
            },
            Err(e) => {
                error!("parse error: {}", e);
                err_response(&Value::Null, -32700, &format!("Invalid JSON request: {e}. Send one UTF-8 JSON object per line with jsonrpc=2.0, method, and the required params; correct this request and resubmit."))
            }
        };
        let mut out = response.to_string();
        out.push('\n');
        if let Err(error) = stdout.write_all(out.as_bytes()).await {
            tracing::warn!(%error, "client disconnected before the reply could be written");
            break;
        }
        if let Err(error) = stdout.flush().await {
            tracing::warn!(%error, "client disconnected before the reply could be flushed");
            break;
        }
    }
    Ok(())
}

#[cfg(test)]
mod agent_json_tests {
    use super::*;

    #[test]
    fn belief_fields_put_content_first_and_posterior_last_even_when_nested() {
        let result = json!({
            "beliefs": [{
                "alpha": 2.0,
                "alpha0": 1.0,
                "beta": 3.0,
                "beta0": 1.0,
                "confidence": 0.5,
                "content": "A useful belief",
                "evidence": [{"snippet": "A source passage"}],
                "id": "belief-id",
                "memory_type": "Fact",
                "probability": 0.4,
                "project": "mimir",
                "extra": "future field"
            }],
            "patterns": []
        });
        let text = agent_json_text(&result).unwrap();
        assert!(
            text.starts_with("{\"beliefs\":[{\"content\":\"A useful belief\",\"id\":\"belief-id\"")
        );
        assert!(text.contains(
            "\"extra\":\"future field\",\"alpha\":2.0,\"beta\":3.0,\"alpha0\":1.0,\"beta0\":1.0}"
        ));
        assert_eq!(serde_json::from_str::<Value>(&text).unwrap(), result);
    }

    #[test]
    fn non_belief_json_keeps_its_fields_and_values() {
        let result = json!({"z": [true, null], "a": {"beta": 2, "content": "not a belief"}});
        let text = agent_json_text(&result).unwrap();
        assert_eq!(serde_json::from_str::<Value>(&text).unwrap(), result);
    }

    #[test]
    fn search_results_refuse_oversized_serialized_utf8_with_retry_guidance() {
        let exact = json!("a".repeat(MAX_SEARCH_RESULT_BYTES - 2));
        let over = json!("é".repeat(MAX_SEARCH_RESULT_BYTES / 2));
        for tool in ["query_document", "query_learning_context"] {
            assert_eq!(
                tool_result_text(tool, &exact).unwrap(),
                agent_json_text(&exact).unwrap()
            );
            let encoded = tool_result_text(tool, &over).unwrap();
            let refusal: Value = serde_json::from_str(&encoded).unwrap();
            assert_eq!(refusal["status"], "needs_correction");
            assert_eq!(refusal["code"], "result_too_large");
            assert_eq!(refusal["tool"], tool);
            assert_eq!(refusal["actual_bytes"], MAX_SEARCH_RESULT_BYTES + 2);
            assert_eq!(refusal["max_bytes"], MAX_SEARCH_RESULT_BYTES);
            assert!(refusal["next_action"]
                .as_str()
                .unwrap()
                .contains("smaller positive limit"));
            assert!(encoded.len() < 1024);
        }
    }

    #[test]
    fn search_limit_keeps_small_results_and_other_tools_unchanged() {
        for (tool, result) in [
            ("query_document", json!([{"content": "a passage"}])),
            (
                "query_learning_context",
                json!({"beliefs": [], "patterns": []}),
            ),
            ("list_beliefs", json!("a".repeat(MAX_SEARCH_RESULT_BYTES))),
        ] {
            assert_eq!(
                tool_result_text(tool, &result).unwrap(),
                agent_json_text(&result).unwrap()
            );
        }
    }

    #[test]
    fn selection_limits_are_optional_and_zero_is_rejected() {
        for (tool, arguments) in [
            ("query_relevant", json!({"context": "anything"})),
            ("query_document", json!({"context": "anything"})),
            (
                "query_learning_context",
                json!({"context": "anything", "project": "mimir"}),
            ),
        ] {
            let mut supplied = arguments.clone();
            assert!(
                admit_tool_arguments(tool, &supplied).is_ok(),
                "omitted limit must remain admissible for {tool}"
            );
            supplied["limit"] = json!(0);
            assert!(
                admit_tool_arguments(tool, &supplied).is_err(),
                "explicit zero limit must be rejected for {tool}"
            );
            supplied["limit"] = json!(1000);
            assert!(
                admit_tool_arguments(tool, &supplied).is_ok(),
                "positive limit must remain admissible for {tool}"
            );
        }
        assert!(
            admit_tool_arguments(
                "query_relevant",
                &json!({"context": "x", "evidence_per_belief": 0})
            )
            .is_err(),
            "explicit zero evidence_per_belief must be rejected"
        );
        assert!(
            admit_tool_arguments("query_relevant", &json!({"context": "x"})).is_ok(),
            "omitted evidence_per_belief must select all grounding passages"
        );
    }

    #[test]
    fn semantic_search_status_matches_the_specification_encoding() {
        use mimir_core::{SemanticSearchStatus, SemanticUnavailableCause};
        assert_eq!(
            serde_json::to_value(SemanticSearchStatus::Performed).unwrap(),
            json!({"status": "performed"})
        );
        assert_eq!(
            serde_json::to_value(SemanticSearchStatus::no_eligible_beliefs()).unwrap(),
            json!({
                "status": "not_needed",
                "reason": "There are no eligible stored beliefs to search."
            })
        );
        let unavailable = serde_json::to_value(SemanticSearchStatus::NotAvailable {
            cause: SemanticUnavailableCause::NotConfigured,
            reason: "why".to_string(),
            next_action: "how".to_string(),
        })
        .unwrap();
        assert_eq!(
            unavailable,
            json!({
                "status": "unavailable",
                "cause": "not_configured",
                "reason": "why",
                "next_action": "how"
            })
        );
    }
}

// ---------------------------------------------------------------------------
// Tool list
// ---------------------------------------------------------------------------
