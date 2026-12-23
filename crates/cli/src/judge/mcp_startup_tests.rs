use super::*;
use std::fs;
use std::path::PathBuf;

fn fixture_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("src/judge/retry_fixture.sh")
}

fn catalogue() -> Value {
    let output = std::process::Command::new("bash")
        .arg(fixture_path())
        .args(["unused", "", "dump-catalogue"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

fn advertised_mut<'a>(catalogue: &'a mut Value, name: &str) -> &'a mut Value {
    catalogue["tools"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|tool| tool["name"] == name)
        .unwrap()
}

#[test]
fn catalogue_requires_host_capability_and_every_typed_review_property() {
    let valid = catalogue();
    let allowed = checked_tools(&valid).unwrap();
    let names: Vec<_> = allowed
        .iter()
        .map(|tool| tool["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        names,
        [
            "get_experience",
            "review_experience",
            "experience_history",
            "query_document",
            "query_relevant",
            "query_learning_context",
            "explain_belief",
            "get_belief",
            "query_intervention",
            "get_contradictions"
        ]
    );
    for tool in &allowed {
        assert_eq!(
            Some(tool),
            valid["tools"]
                .as_array()
                .unwrap()
                .iter()
                .find(|original| original["name"] == tool["name"])
        );
    }
    let mut absent = valid.clone();
    absent["tools"]
        .as_array_mut()
        .unwrap()
        .retain(|tool| tool["name"] != "learning_capabilities");
    assert!(checked_tools(&absent).is_err());
    for wrong in [Value::Null, json!("array"), json!(1)] {
        let mut invalid = valid.clone();
        advertised_mut(&mut invalid, "learning_capabilities")["inputSchema"]["type"] = wrong;
        assert!(checked_tools(&invalid).is_err());
    }
    for field in [
        "experience_id",
        "experience_revision",
        "reviewer",
        "rationale",
        "decision",
        "evidence_index",
        "feedback",
        "candidates",
    ] {
        for wrong in [Value::Null, json!("boolean")] {
            let mut invalid = valid.clone();
            advertised_mut(&mut invalid, "review_experience")["inputSchema"]["properties"]
                ["review"]["properties"][field]["type"] = wrong;
            assert!(checked_tools(&invalid).is_err(), "accepted invalid {field}");
        }
    }
}

#[test]
fn catalogue_keeps_first_match_and_optional_advertised_definitions() {
    let mut valid = catalogue();
    let duplicate = advertised_mut(&mut valid, "review_experience").clone();
    advertised_mut(&mut valid, "review_experience")["inputSchema"]["properties"]["review"]
        ["properties"]["decision"]["type"] = json!("array");
    valid["tools"].as_array_mut().unwrap().push(duplicate);
    assert!(
        checked_tools(&valid).is_err(),
        "a later duplicate replaced the invalid first definition"
    );

    let mut valid = catalogue();
    for name in ["get_lesson_assessment", "lesson_assessment_history"] {
        valid["tools"]
            .as_array_mut()
            .unwrap()
            .push(json!({"name":name,"description":"original",
            "inputSchema":{"properties":{"project":{"type":"string"},"belief_id":{"type":"string"},
            "scope":{"type":"string"},"rubric":{"type":"string"}}}}));
    }
    valid["tools"]
        .as_array_mut()
        .unwrap()
        .push(json!({"name":"get_learning_review",
        "inputSchema":{"properties":{"id":{"type":"string"}}}}));
    assert_eq!(checked_tools(&valid).unwrap().len(), 13);
    for name in [
        "get_lesson_assessment",
        "lesson_assessment_history",
        "get_learning_review",
    ] {
        let mut malformed = valid.clone();
        advertised_mut(&mut malformed, name)["inputSchema"] = Value::Null;
        assert!(checked_tools(&malformed).is_err());
    }
}

fn capabilities() -> Value {
    json!({"contract_version":5,"assessment_model_version":1,"item_accounting":true,
        "typed_learning_items":true,"revision_owned_assessments":true,
        "legacy_graph_probability_unchanged":true})
}

#[test]
fn capabilities_require_exact_versions_and_all_boolean_support_flags() {
    let valid = capabilities();
    validate_learning_capabilities(&valid).unwrap();
    for field in ["contract_version", "assessment_model_version"] {
        for wrong in [
            Value::Null,
            json!(-1),
            json!(0),
            json!(2),
            json!(2.0),
            json!("2"),
            json!(true),
        ] {
            let mut invalid = valid.clone();
            invalid[field] = wrong;
            assert!(
                validate_learning_capabilities(&invalid).is_err(),
                "accepted invalid {field}"
            );
        }
    }
    for field in [
        "item_accounting",
        "typed_learning_items",
        "revision_owned_assessments",
        "legacy_graph_probability_unchanged",
    ] {
        for wrong in [Value::Null, json!(false), json!(1), json!("true")] {
            let mut invalid = valid.clone();
            invalid[field] = wrong;
            assert!(
                validate_learning_capabilities(&invalid).is_err(),
                "accepted invalid {field}"
            );
        }
    }
    for field in valid.as_object().unwrap().keys() {
        let mut absent = valid.clone();
        absent.as_object_mut().unwrap().remove(field);
        assert!(validate_learning_capabilities(&absent).is_err());
    }
    for invalid in [Value::Null, json!([]), json!("2.1.0")] {
        assert!(validate_learning_capabilities(&invalid).is_err());
    }
    let mut extended = valid;
    extended["future_field"] = json!({"ignored":true});
    validate_learning_capabilities(&extended).unwrap();
}

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!("mimir-startup-{}", uuid::Uuid::new_v4()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    async fn start(&self, mode: &str) -> Result<Client> {
        Client::start(
            "bash",
            &[
                fixture_path().to_string_lossy().into_owned(),
                "00000000-0000-4000-8000-000000000001".into(),
                String::new(),
                mode.into(),
                self.0.join("requests").to_string_lossy().into_owned(),
                self.0.join("pids").to_string_lossy().into_owned(),
            ],
            &self.0.join("unused config.toml"),
        )
        .await
    }

    fn requests(&self) -> Vec<Value> {
        fs::read_to_string(self.0.join("requests"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect()
    }

    fn pids(&self) -> Vec<u32> {
        fs::read_to_string(self.0.join("pids"))
            .unwrap()
            .lines()
            .map(|line| line.parse().unwrap())
            .collect()
    }

    async fn stopped(&self) {
        for pid in self.pids() {
            // The pidfd exit notification is the event: no polling interval
            // and no invented deadline (issue #469 items 256/356/377).
            let fd = unsafe {
                libc::syscall(libc::SYS_pidfd_open, pid as libc::c_int, 0) as libc::c_int
            };
            if fd >= 0 {
                let mut pollfd = libc::pollfd {
                    fd,
                    events: libc::POLLIN,
                    revents: 0,
                };
                assert_eq!(
                    unsafe { libc::poll(&mut pollfd, 1, -1) },
                    1,
                    "pidfd poll failed for {pid}"
                );
                unsafe { libc::close(fd) };
            } else {
                // Sandboxed runners can block the pidfd syscall; fall back
                // to bounded existence polling of the owned child process.
                for _ in 0..500 {
                    if unsafe { libc::kill(pid as libc::c_int, 0) } != 0 {
                        break;
                    }
                    tokio::time::sleep(std::time::Duration::from_millis(20)).await;
                }
                if unsafe { libc::kill(pid as libc::c_int, 0) } == 0 {
                    panic!("process {pid} did not stop");
                }
            }
        }
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[tokio::test]
async fn startup_and_calls_share_ids_and_owned_process_group() {
    let fixture = Fixture::new();
    let mut client = fixture.start("").await.unwrap();
    assert_eq!(
        fs::read_to_string(fixture.0.join("pids.config")).unwrap(),
        fixture.0.join("unused config.toml").to_string_lossy()
    );
    let pids = fixture.pids();
    assert_eq!(client.child.id(), Some(pids[0]));
    assert_eq!(unsafe { libc::getpgid(pids[0] as i32) }, pids[0] as i32);
    assert_ne!(unsafe { libc::getpgrp() }, pids[0] as i32);
    client
        .notify("notifications/initialized", json!({}))
        .await
        .unwrap();
    client.tool("pending_experiences", json!({})).await.unwrap();
    client.request("tools/list", json!({})).await.unwrap();
    drop(client);
    fixture.stopped().await;
    let requests = fixture.requests();
    assert_eq!(requests.len(), 7);
    let methods: Vec<_> = requests
        .iter()
        .map(|r| r["method"].as_str().unwrap())
        .collect();
    assert_eq!(
        &methods[..4],
        [
            "initialize",
            "notifications/initialized",
            "tools/list",
            "tools/call"
        ]
    );
    assert!(requests[1].get("id").is_none());
    assert_eq!(
        requests[3]["params"],
        json!({"name":"learning_capabilities","arguments":{}})
    );
    assert!(requests[4].get("id").is_none());
    let ids = requests
        .iter()
        .filter_map(|request| request.get("id"))
        .map(|id| id.as_str().expect("correlation IDs are hexadecimal text"))
        .collect::<Vec<_>>();
    assert_eq!(ids.len(), 5);
    assert!(ids
        .iter()
        .all(|id| id.len() == 32 && id.bytes().all(|byte| byte.is_ascii_hexdigit())));
    assert_eq!(
        ids.iter().collect::<std::collections::HashSet<_>>().len(),
        ids.len()
    );
}

#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
#[tokio::test]
async fn rejected_capability_stops_before_selection_and_drops_owned_children() {
    let fixture = Fixture::new();
    let error = fixture
        .start("bad-capabilities")
        .await
        .err()
        .expect("incompatible startup succeeded");
    assert!(error.to_string().contains("item accounting is unavailable"));
    fixture.stopped().await;
    let requests = fixture.requests();
    assert_eq!(requests.len(), 4);
    assert_eq!(requests[3]["params"]["name"], "learning_capabilities");
}

#[tokio::test]
async fn complete_large_frames_and_notification_sequences_are_accepted() {
    let fixture = Fixture::new();
    let mut client = fixture.start("large-notifications").await.unwrap();
    let result = client
        .tool("get_experience", json!({"padding":"x".repeat(1048577)}))
        .await
        .unwrap();
    assert_eq!(result["revision"], 1);
    drop(client);
    fixture.stopped().await;
}

#[tokio::test]
async fn bounded_search_shrinks_without_losing_the_request_or_refusal() {
    let fixture = Fixture::new();
    let mut client = fixture.start("").await.unwrap();
    let args = json!({"context":"recorded observation","project":"fixture"});
    let result = client
        .tool("query_learning_context", args.clone())
        .await
        .unwrap();
    assert_eq!(result, json!({"beliefs":[],"patterns":[]}));
    let mut explicit = args.clone();
    explicit["limit"] = json!(4);
    let error = client.tool("query_document", explicit).await.unwrap();
    assert_eq!(error["code"], "result_too_large");
    assert_eq!(error["next_action"], "Narrow the query");
    assert_eq!(error["actual_bytes"], 1100000);
    client.stop().await;
    let sent: Vec<_> = fixture
        .requests()
        .into_iter()
        .filter(|r| {
            matches!(
                r["params"]["name"].as_str(),
                Some("query_learning_context" | "query_document")
            )
        })
        .map(|r| r["params"].clone())
        .collect();
    let expected: Vec<_> = [5, 2, 1, 4, 2, 1]
        .iter()
        .enumerate()
        .map(|(i, n)| {
            let mut parameters = args.clone();
            parameters["limit"] = json!(n);
            let name = if i < 3 {
                "query_learning_context"
            } else {
                "query_document"
            };
            json!({"name":name,"arguments":parameters})
        })
        .collect();
    assert_eq!(sent, expected);
}

#[test]
fn bounded_search_preserves_smaller_limits_and_refuses_uncertain_writes() {
    for n in 1..=10 {
        assert_eq!(search_limit(&json!({"limit":n})).unwrap(), n.min(5));
    }
    for n in [json!(0), json!(-1), json!("2"), Value::Null] {
        assert!(search_limit(&json!({"limit":n})).is_err());
    }
    let reply = json!({"status":"needs_input","reason":"Provider unavailable"});
    let envelope = json!({"isError":true,"content":[{"type":"text","text":reply.to_string()}]});
    assert_eq!(
        decode_result("query_document", envelope.clone()).unwrap(),
        reply
    );
    assert!(decode_result("review_experience", envelope).is_err());
    assert!(decode_result(
        "query_document",
        json!({"isError":true,"content":[{"type":"text","text":"{}"}]})
    )
    .is_err());
}
