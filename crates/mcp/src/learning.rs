use anyhow::{anyhow, Context, Result};
use mimir_core::{
    validation::{Code, Refusal, Segment},
    MimirService,
};
use serde_json::{json, Value};

pub fn tools() -> Vec<Value> {
    let uuid = json!({"type":"string","format":"uuid"});
    let feedback = json!({"type":"object","additionalProperties":false,"properties":{
        "belief_id":uuid,"verdict":{"enum":["support","defeat"]},"weight":{"type":"number","minimum":0,"maximum":1}},"required":["belief_id","verdict","weight"]});
    let candidate = json!({"oneOf":[
        {"type":"object","additionalProperties":false,"properties":{"kind":{"const":"belief"},"key":{"type":"string","minLength":1},"content":{"type":"string","minLength":1},"memory_type":{"enum":["Fact","Experiential"]},"supporting_passage_id":{"type":"string","format":"uuid","description":"Required for a new belief. Use query_document and read the indexed passage before supplying its UUID. For an existing key, repeat the original declaration exactly, including its passage ID if present. Omit an absent field instead of sending null."}},"required":["kind","key","content"]},
        {"type":"object","additionalProperties":false,"properties":{"kind":{"const":"pattern"},"key":{"type":"string","minLength":1},"situation":{"type":"string","minLength":1},"approach":{"type":"string","minLength":1}},"required":["kind","key","situation","approach"]}
    ]});
    let text = json!({"type":"string","minLength":1,"pattern":"\\S"});
    let evidence = [
        ("measurement","metric value unit conditions"),
        ("comparison","metric baseline result unit conditions"),
        ("verification","property method expected actual"),
        ("failure","operation error diagnostic"),
        ("user_feedback","decision feedback"),
        ("counterexample","claim conditions observation")
    ].map(|(kind,fields)|{
        let mut properties=json!({"type":{"const":kind}});
        let mut required=vec!["type"];
        for field in fields.split_whitespace(){
            required.push(field);
            properties[field]=if matches!(field,"baseline"|"result"|"value"){json!({"type":"number"})}else{text.clone()};
        }
        json!({"type":"object","additionalProperties":false,"properties":properties,"required":required})
    });
    vec![
        json!({"name":"get_learning_review","description":"Read current review status and extracted items atomically. A null review with unresolved_items records processing without a learning change. A lower reviewed_revision means pending; unresolved coverage is not complete extraction.","inputSchema":{"type":"object","properties":{"id":uuid},"required":["id"]}}),
        json!({"name":"learning_capabilities","description":"Read the installed typed learning contract and assessment model version.","inputSchema":{"type":"object","properties":{},"additionalProperties":false}}),
        json!({"name":"get_lesson_assessment","description":"Get separate numeric correctness and usefulness for an explicit lesson, applicability scope and benefit rubric. Uses current review versions only; never grants authority. Values are uncalibrated and distinct from generic graph probability.","inputSchema":{"type":"object","properties":{"project":{"type":"string"},"belief_id":uuid,"scope":{"type":"string"},"rubric":{"type":"string"}},"required":["project","belief_id","scope","rubric"]}}),
        json!({"name":"lesson_assessment_history","description":"Page through immutable assessment contributions with active/stale status and exact experience/review revisions. Evidence indices address that experience version.","inputSchema":{"type":"object","properties":{"project":{"type":"string"},"belief_id":uuid,"scope":{"type":"string"},"rubric":{"type":"string"},"offset":{"type":"integer","minimum":0},"limit":{"type":"integer","minimum":1}},"required":["project","belief_id","scope","rubric"]}}),
        json!({"name":"explain_belief","description":"Inspect the belief's incoming reasoning edges and a requested page of active evidence-backed reviews. Follow experience_id with get_experience or experience_history for observations and past revisions. This explains provenance, not causal identification.","inputSchema":{"type":"object","properties":{"id":uuid,"offset":{"type":"integer","minimum":0,"default":0},"limit":{"type":"integer","minimum":1,"description":"Omit to return all matching reviews."}},"required":["id"]}}),
        json!({"name":"record_experience","description":"Propose one reusable lesson from a completed action. Include typed evidence. Create with expected_revision 0 and no id. For corrections supply the returned UUID and current positive revision. Only an independent judge can publish it.","inputSchema":{"type":"object","properties":{
        "expected_revision":{"type":"integer","minimum":0},
        "experience":{"type":"object","additionalProperties":false,"properties":{
            "id":uuid,"project":text,"problem":text,"conditions":{"type":"array","items":text,"minItems":1,"uniqueItems":true},
            "decision":text,"reasoning":text,"expectation":text,"observation":text,"lesson":text,"applicability":text,
            "outcome":{"enum":["success","failure"]},
            "evidence":{"type":"array","minItems":1,"uniqueItems":true,"items":{"oneOf":evidence}},
            "belief_ids":{"type":"array","uniqueItems":true,"items":uuid},"pattern_id":uuid},
            "required":["project","problem","conditions","decision","reasoning","expectation","observation","outcome","lesson","applicability","evidence"]}},
        "required":["experience","expected_revision"],"oneOf":[
            {"properties":{"expected_revision":{"const":0},"experience":{"not":{"required":["id"]}}}},
            {"properties":{"expected_revision":{"minimum":1},"experience":{"required":["id"]}}}
        ]}}),
        json!({"name":"pending_experiences","description":"Get new or changed experiences awaiting review, oldest first. Omit limit for all matching experiences, or supply a positive count. Successful review removes that exact version; failed/stale submissions leave it pending. A judge may temporarily exclude deferred IDs; an empty filtered array does not prove the whole queue is empty. No claim or lease; concurrent reviewers use revision checks.","inputSchema":{"type":"object","properties":{"project":{"type":"string"},"limit":{"type":"integer","minimum":1},"exclude_ids":{"type":"array","items":uuid}}}}),
        json!({"name":"review_experience","description":"Judge session only. Reinforce independent use of the recorded pattern_id with evidence_index and no candidate or feedback. Accept a new procedure only for an unlinked proposal. Accept a grounded belief or confirm or contradict one existing belief. Reject and duplicate discard the pending proposal without learning.","inputSchema":{"type":"object","properties":{
            "expected_review_revision":{"type":"integer","minimum":0},
            "review":{"type":"object","additionalProperties":false,"properties":{
                "experience_id":uuid,"experience_revision":{"type":"integer","minimum":1},"reviewer":{"type":"string"},"rationale":{"type":"string"},
                "decision":{"type":"string","enum":["accept","reinforce","confirm","contradict","reject","duplicate"]},
                "evidence_index":{"type":"integer","minimum":0},
                "feedback":{"type":"array","minItems":1,"maxItems":1,"items":feedback},
                "candidates":{"type":"array","minItems":1,"maxItems":1,"items":candidate}},
                "required":["experience_id","experience_revision","reviewer","rationale","decision"]}},"required":["review","expected_review_revision"]}}),
        json!({"name":"get_experience","description":"Inspect current experience and revision tokens for safe correction or review.","inputSchema":{"type":"object","properties":{"id":uuid},"required":["id"]}}),
        json!({"name":"experience_history","description":"Inspect immutable experience and review versions, including superseded judgments and their rationale.","inputSchema":{"type":"object","properties":{"id":uuid},"required":["id"]}}),
        json!({"name":"query_learning_context","description":"Retrieve relevant beliefs and situation-matched procedures with outcome counts and Beta(1,1) success estimates. Agent reports and unknown outcomes do not count as measured success. Counts include current experience versions in this project only; retrieval is not successful use. Pattern matching is lexical; beliefs use existing hybrid retrieval. The reply carries semantic_search availability: lexical/graph results obtained without semantic retrieval are degraded, not complete.","inputSchema":{"type":"object","properties":{"context":{"type":"string"},"project":{"type":"string"},"limit":{"type":"integer","minimum":1,"description":"Optional positive result count. Omit for all matching beliefs and patterns; zero is invalid. Results larger than 1 MiB are refused with guidance to narrow the search."}},"required":["context","project"]}}),
    ]
}
fn required<'a>(args: &'a Value, key: &str) -> Result<&'a Value> {
    args.get(key).ok_or_else(|| anyhow!("missing '{key}'"))
}
fn text<'a>(args: &'a Value, key: &str) -> Result<&'a str> {
    required(args, key)?
        .as_str()
        .ok_or_else(|| anyhow!("'{key}' must be a string"))
}
fn integer(args: &Value, key: &str) -> Result<i64> {
    required(args, key)?
        .as_i64()
        .ok_or_else(|| anyhow!("'{key}' must be an integer"))
}
fn limit(args: &Value) -> Result<Option<usize>> {
    args.get("limit")
        .map(|x| {
            x.as_u64()
                .and_then(|n| usize::try_from(n).ok())
                .filter(|count| *count > 0)
                .ok_or_else(|| anyhow!("Supply a positive limit or omit it to return all matches."))
        })
        .transpose()
}
pub fn capabilities() -> Value {
    json!({"contract_version":5,"item_accounting":true,"assessment_model_version":1,"typed_learning_items":true,"revision_owned_assessments":true,"legacy_graph_probability_unchanged":true})
}

pub async fn call(svc: &MimirService, name: &str, args: &Value) -> Result<Value> {
    call_in_session(
        svc,
        name,
        args,
        std::env::var("MIMIR_JUDGE_SESSION").as_deref() == Ok("1"),
    )
    .await
}
pub(super) async fn call_in_session(
    svc: &MimirService,
    name: &str,
    args: &Value,
    judge: bool,
) -> Result<Value> {
    Ok(match name {
        "learning_capabilities" => capabilities(),
        "get_lesson_assessment" => {
            svc.lesson_assessment(
                text(args, "project")?,
                text(args, "belief_id")?.parse()?,
                text(args, "scope")?,
                text(args, "rubric")?,
            )
            .await?
        }
        "lesson_assessment_history" => {
            svc.lesson_assessment_history(
                text(args, "project")?,
                text(args, "belief_id")?.parse()?,
                text(args, "scope")?,
                text(args, "rubric")?,
                args.get("offset")
                    .map(|v| {
                        v.as_u64()
                            .and_then(|x| usize::try_from(x).ok())
                            .ok_or_else(|| anyhow!("invalid offset"))
                    })
                    .transpose()?
                    .unwrap_or(0),
                limit(args)?,
            )
            .await?
        }
        "explain_belief" => {
            svc.explain_belief(
                text(args, "id")?.parse()?,
                args.get("offset")
                    .map(|v| {
                        v.as_u64()
                            .and_then(|n| usize::try_from(n).ok())
                            .ok_or_else(|| anyhow!("offset must be nonnegative"))
                    })
                    .transpose()?
                    .unwrap_or(0),
                limit(args)?,
            )
            .await?
        }
        "record_experience" => {
            let expected = integer(args, "expected_revision").map_err(|_| Refusal::invalid(
                Code::InvalidNumber,
                vec![Segment::Key("expected_revision".into())],
                "Use 0 to create an experience or the current revision returned by get_experience to correct one.",
            ))?;
            let raw = required(args, "experience")?;
            let identity_fault = |message| Refusal::invalid(
                Code::WrongIdentity,
                vec![Segment::Key("experience".into()), Segment::Key("id".into())],
                message,
            );
            let malformed = |error: serde_json::Error| Refusal::invalid(
                Code::MalformedInput,
                vec![Segment::Key("experience".into())],
                format!("Correct the experience object and resubmit. {error}"),
            );
            if expected == 0 {
                let input = raw.as_object().context("experience must be an object")?.clone();
                if input.contains_key("id") {
                    return Err(identity_fault("Remove experience.id to create an experience. PostgreSQL assigns the UUID in the response.").into());
                }
                let proposal:mimir_core::proposal::Proposal=serde_json::from_value(Value::Object(input)).map_err(malformed)?;
                let draft=proposal.into_experience(())?;
                serde_json::to_value(svc.create_experience(&draft).await?)?
            } else {
                if raw.get("id").and_then(Value::as_str).and_then(|id| uuid::Uuid::parse_str(id).ok()).is_none() {
                    return Err(identity_fault("Supply the stored experience UUID and its current revision to correct an experience.").into());
                }
                let mut data=raw.clone();
                let id=serde_json::from_value(data["id"].take()).map_err(malformed)?;
                data.as_object_mut().unwrap().remove("id");
                let proposal:mimir_core::proposal::Proposal=serde_json::from_value(data).map_err(malformed)?;
                let submitted=proposal.into_experience(id)?;
                serde_json::to_value(svc.record_experience(&submitted, expected).await?)?
            }
        }
        "review_experience" => {
            anyhow::ensure!(judge,"Only the judge may decide proposals");
            let review:mimir_core::learning::Review=serde_json::from_value(required(args,"review")?.clone())?;
            anyhow::ensure!(review.decision.is_some(),"Supply a final decision");
            let result=svc.review_supported_experience(&review,integer(args,"expected_review_revision")?).await?;
            if review.discards(){json!({"discarded":true,"decision":review.decision})}else{serde_json::to_value(result)?}
        },
        "get_learning_review" => svc.learning_review(text(args, "id")?.parse()?).await?,
        "get_experience" => {
            serde_json::to_value(svc.get_experience(text(args, "id")?.parse()?).await?)?
        }
        "experience_history" => svc.experience_history(text(args, "id")?.parse()?).await?,
        "pending_experiences" => serde_json::to_value(
            svc.select_pending_experiences(
                args.get("project")
                    .map(|_| text(args, "project"))
                    .transpose()?,
                args.get("limit").map(|value| value.as_u64().and_then(|count| usize::try_from(count).ok()).filter(|count| *count > 0).ok_or_else(|| anyhow!("limit must be a positive integer when supplied; omit it to select all pending work"))).transpose()?,
                &args
                    .get("exclude_ids")
                    .map(|ids| serde_json::from_value::<Vec<uuid::Uuid>>(ids.clone()))
                    .transpose()?
                    .unwrap_or_default(),
            )
            .await?,
        )?,
        "query_learning_context" => serde_json::to_value(
            svc.query_learning_context(
                text(args, "context")?,
                text(args, "project")?,
                limit(args)?,
            )
            .await?,
        )?,
        _ => anyhow::bail!("unknown learning tool"),
    })
}

// Mimir.LearningWire specifies field order. Use the advertised shapes for
// types and required fields, walking a child only when its turn is reached.
use mimir_core::json_input::FieldOrder;

fn record_fields(name: &str, value: &Value) -> &'static [&'static str] {
    match name {
        "provenance" => &["basis", "reference"],
        "experience" => &[
            "id",
            "project",
            "problem",
            "conditions",
            "decision",
            "reasoning",
            "expectation",
            "observation",
            "outcome",
            "lesson",
            "applicability",
            "evidence",
            "belief_ids",
            "pattern_id",
        ],
        "evidence" => &[
            "type",
            "metric",
            "value",
            "baseline",
            "result",
            "unit",
            "conditions",
            "property",
            "method",
            "expected",
            "actual",
            "operation",
            "error",
            "diagnostic",
            "decision",
            "feedback",
            "claim",
            "observation",
        ],
        "review" => &[
            "experience_id",
            "experience_revision",
            "reviewer",
            "rationale",
            "decision",
            "evidence_index",
            "feedback",
            "candidates",
        ],
        "feedback" => &["belief_id", "verdict", "weight"],
        "links" => &["from_id", "to_id", "relation", "weight"],
        "candidate_feedback" => &["target", "verdict", "weight"],
        "candidate_links" => &["from", "to", "relation", "weight"],
        "target" | "from" | "to" if value.get("belief_id").is_some() => &["belief_id"],
        "target" | "from" | "to" => &["candidate_key"],
        "candidates" if value["kind"] == "pattern" => &["kind", "key", "situation", "approach"],
        "candidates" => &[
            "kind",
            "key",
            "content",
            "memory_type",
            "supporting_passage_id",
        ],
        "assessments" => &[
            "target",
            "scope",
            "rubric",
            "correctness",
            "usefulness",
            "evidence_indices",
            "item_ids",
            "rationale",
            "item_keys",
        ],
        "correctness" | "usefulness" => &["value", "weight"],
        "learning_items" | "extracted_items" => &[
            "id",
            "key",
            "kind",
            "actor",
            "statement",
            "conditions",
            "predictions",
        ],
        "predictions" => &[
            "quantity",
            "value",
            "unit",
            "probability",
            "lower",
            "upper",
            "horizon",
            "recorded_at",
            "inferred",
        ],
        _ => unreachable!("missing nested decoder for {name}"),
    }
}

pub(super) fn decode_record(
    name: &str,
    schema: &Value,
    value: &Value,
    order: Option<&FieldOrder>,
    create: bool,
) -> Result<(), Refusal> {
    let mut path = vec![Segment::Key(name.into())];
    decode_field(name, schema, value, order, &mut path, create)
}

fn decode_field(
    name: &str,
    schema: &Value,
    value: &Value,
    order: Option<&FieldOrder>,
    path: &mut Vec<Segment>,
    create: bool,
) -> Result<(), Refusal> {
    fn bad(path: &[Segment], why: &str) -> Refusal {
        Refusal::invalid(Code::MalformedInput, path.to_vec(), why)
    }
    if let Some(items) = schema.get("items") {
        let array = value
            .as_array()
            .ok_or_else(|| bad(path, "Expected an array."))?;
        for (i, item) in array.iter().enumerate() {
            path.push(Segment::Index(i));
            decode_field(
                name,
                items,
                item,
                order.and_then(|o| o.index(i)),
                path,
                create,
            )?;
            path.pop();
        }
        return Ok(());
    }
    let schema = if let Some(options) = schema["oneOf"].as_array() {
        if !value.is_object() {
            return Err(bad(path, "expected an object"));
        }
        if name == "evidence" {
            options
                .iter()
                .find(|s| s["properties"]["type"]["const"] == value["type"])
                .ok_or_else(|| bad(path, "Supply an advertised evidence type."))?
        } else if name == "candidates" {
            options
                .iter()
                .find(|s| s["properties"]["kind"]["const"] == value["kind"])
                .ok_or_else(|| {
                    path.push(Segment::Key("kind".into()));
                    bad(path, "Supply the candidate kind belief or pattern.")
                })?
        } else {
            let target = if value.get("belief_id").is_some() {
                "belief_id"
            } else {
                "candidate_key"
            };
            options
                .iter()
                .find(|s| s["properties"].get(target).is_some())
                .expect("target alternative")
        }
    } else {
        schema
    };
    if let Some(properties) = schema.get("properties") {
        let obj = value
            .as_object()
            .ok_or_else(|| bad(path, "expected an object"))?;
        let fields = record_fields(name, value);
        if let Some(key) = order
            .into_iter()
            .flat_map(|o| &o.keys)
            .chain(obj.keys())
            .find(|key| properties.get(*key).is_none())
        {
            path.push(Segment::Key(key.clone()));
            return Err(bad(
                path,
                "Unknown field. Remove it or use an advertised name.",
            ));
        }
        for &field in fields {
            path.push(Segment::Key(field.into()));
            let identity = name == "experience" && field == "id";
            if identity && create && obj.contains_key(field) {
                return Err(Refusal::invalid(Code::UnsupportedCombination,path.clone(),"Remove experience.id to create an experience. PostgreSQL assigns the UUID in the response."));
            }
            let required = identity && !create
                || schema["required"]
                    .as_array()
                    .is_some_and(|keys| keys.iter().any(|k| k == field));
            if let Some(child) = obj.get(field) {
                let nullable_item = matches!(name, "learning_items" | "extracted_items")
                    && matches!(field, "id" | "key");
                if !(nullable_item && child.is_null()) {
                    decode_field(
                        field,
                        &properties[field],
                        child,
                        order.and_then(|o| o.field(field)),
                        path,
                        create,
                    )?;
                }
            } else if required {
                return Err(bad(path, "required field is missing"));
            }
            path.pop();
        }
        return Ok(());
    }
    // CandidateWire recognizes all memory types. Persistence is a
    // review rule, applied after decoding the expected revision.
    if name == "memory_type" && value == "Working" {
        return Ok(());
    }
    if name == "experience_revision" && value.is_u64() && !value.is_i64() {
        return Err(Refusal::invalid(
            Code::InvalidNumber,
            path.clone(),
            "integer exceeds field range",
        ));
    }
    let matches = |kind: &str| match kind {
        "integer" if name == "experience_revision" => value.is_i64(),
        "integer" => value.is_u64(),
        "number" => value.is_number(),
        "boolean" => value.is_boolean(),
        "string" => value.is_string(),
        "null" => value.is_null(),
        _ => false,
    };
    if name == "evidence_indices" && value.as_i64().is_some_and(|x| x < 0) {
        return Err(Refusal::invalid(
            Code::InvalidNumber,
            path.clone(),
            "Use a nonnegative evidence index.",
        ));
    }
    let valid = match &schema["type"] {
        Value::String(kind) => matches(kind),
        Value::Array(types) => types.iter().filter_map(Value::as_str).any(matches),
        _ => true,
    };
    if !valid
        || schema["enum"]
            .as_array()
            .is_some_and(|choices| !choices.contains(value))
    {
        return Err(bad(
            path,
            "Supply a value of the type and kind advertised by tools/list.",
        ));
    }
    if (schema["format"] == "uuid" || name == "pattern_id")
        && value
            .as_str()
            .is_some_and(|v| uuid::Uuid::parse_str(v).is_err())
    {
        return Err(bad(path, "Supply the stored UUID."));
    }
    Ok(())
}
