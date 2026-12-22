//! Text-only harness adapters. Model output is a request to the host, never
//! direct access to the database or MCP process.
use super::{
    config::{Backend as Kind, LlmConfig},
    interaction, process,
    runner::{Action, Backend},
    state::SourceFailure,
};
use anyhow::{anyhow, bail, ensure, Context, Result};
use mimir_core::learning::ExperienceState;
use serde_json::{json, Value};
use std::collections::VecDeque;
use std::fs::{self, OpenOptions};
use std::future::Future;
use std::io::{Read, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::pin::Pin;
use uuid::Uuid;

/// A provider-declared usage limit (e.g. the claude.ai 5-hour window). The
/// judge classifies it separately from an opaque backend failure: the repair
/// wait arms an automatic resume at the provider-declared reset instead of
/// waiting for a human SIGHUP. The message carries the provider's own text.
#[derive(Debug)]
pub struct ProviderLimit {
    pub message: String,
}
impl std::fmt::Display for ProviderLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)
    }
}
impl std::error::Error for ProviderLimit {}

/// The provider's own message when the envelope declares a usage limit.
fn usage_limit_message(wrapper: &Value) -> Option<String> {
    (wrapper["api_error"].as_str() == Some("usage_limit_reached")).then(|| {
        wrapper["result"]
            .as_str()
            .unwrap_or("no detail")
            .to_string()
    })
}

/// Classify a failed harness exit: a provider usage limit declared in the
/// captured output becomes a ProviderLimit carrying the provider's message.
fn classify_exit(error: &anyhow::Error) -> Option<ProviderLimit> {
    let exit = error.downcast_ref::<process::HarnessExit>()?;
    let envelope = serde_json::from_str::<Value>(&exit.output).ok()?;
    usage_limit_message(&envelope).map(|message| ProviderLimit { message })
}

struct RunDir(PathBuf);
impl RunDir {
    fn new() -> Result<Self> {
        let base = std::env::temp_dir().join("mimir");
        if !base.exists() {
            fs::DirBuilder::new().mode(0o700).create(&base)?;
        }
        ensure!(
            base.is_dir() && !fs::symlink_metadata(&base)?.file_type().is_symlink(),
            "unsafe harness temp root"
        );
        let path = base.join(format!("judge-{}", Uuid::new_v4()));
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        Ok(Self(path))
    }
    fn path(&self) -> &Path {
        &self.0
    }
    fn write(&self, name: &str, bytes: &[u8]) -> Result<PathBuf> {
        let path = self.0.join(name);
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(&path)?;
        file.write_all(bytes)?;
        Ok(path)
    }
}
impl Drop for RunDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn read_answer(path: &Path) -> Result<Vec<u8>> {
    let mut file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
        .open(path)
        .map_err(|error| anyhow!("harness answer is missing: {error}"))?;
    ensure!(file.metadata()?.is_file(), "invalid harness answer");
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes)?;
    Ok(bytes)
}

fn parse_reply(value: Value) -> Result<(Value, VecDeque<Action>)> {
    let actions = interaction::decode(value.clone());
    Ok((value, actions))
}

pub struct Harness<'a> {
    config: &'a LlmConfig,
    program: String,
    history: Vec<Value>,
    selected_id: Option<Uuid>,
    checked: bool,
    pending: VecDeque<Action>,
}

impl<'a> Harness<'a> {
    pub fn new(config: &'a LlmConfig) -> Result<Self> {
        let program = match config.backend {
            Kind::ClaudeCode => "claude",
            Kind::Codex => "codex",
            Kind::Command => config
                .command
                .as_deref()
                .ok_or_else(|| anyhow!("missing command"))?,
            Kind::Api => bail!("API backend is not a harness"),
        };
        Ok(Self::with_program(config, program))
    }

    fn with_program(config: &'a LlmConfig, program: &str) -> Self {
        Self {
            config,
            program: program.into(),
            history: Vec::new(),
            selected_id: None,
            checked: false,
            pending: VecDeque::new(),
        }
    }

    async fn check_capabilities(&mut self, work: &RunDir) -> Result<()> {
        if self.checked || self.config.backend == Kind::Command {
            return Ok(());
        }
        let args: Vec<String> = if self.config.backend == Kind::Codex {
            vec!["exec".into(), "--help".into()]
        } else {
            vec!["--help".into()]
        };
        let output = process::run(&self.program, &args, work.path(), b"")
            .await
            .context("harness capability check failed")?;
        let help = String::from_utf8(output.stdout).map_err(|_| anyhow!("invalid harness help"))?;
        let required: &[&str] = if self.config.backend == Kind::Codex {
            &[
                "--ignore-user-config",
                "--ignore-rules",
                "--ephemeral",
                "--sandbox",
                "--output-schema",
                "--output-last-message",
                "--json",
                "--skip-git-repo-check",
                "--model",
                "--config",
            ]
        } else {
            &[
                "--print",
                "--restricted",
                "--tools",
                "--strict-mcp-config",
                "--mcp-config",
                "--disable-slash-commands",
                "--no-session-persistence",
                "--output-format",
                "--json-schema",
                "--permission-mode",
                "--permission-prompts",
                "--settings",
                "--model",
            ]
        };
        ensure!(
            required.iter().all(|flag| help.contains(flag)),
            "installed harness lacks required isolation or output flags"
        );
        self.checked = true;
        Ok(())
    }

    fn arguments(&self, work: &RunDir, schema: &Value) -> Result<Vec<String>> {
        let schema_json = schema.to_string();
        let model = self.config.model.clone();
        Ok(match self.config.backend {
            Kind::ClaudeCode => {
                let empty_mcp = work.write("mcp.json", br#"{"mcpServers":{}}"#)?;
                let args = vec![
                    "--print",
                    "--model",
                    &model,
                    "--restricted",
                    "--tools",
                    "",
                    "--permission-mode",
                    "dontAsk",
                    "--permission-prompts",
                    "none",
                    "--settings",
                    r#"{"disableAllHooks":true}"#,
                    "--disable-slash-commands",
                    "--mcp-config",
                    empty_mcp
                        .to_str()
                        .ok_or_else(|| anyhow!("invalid temp path"))?,
                    "--strict-mcp-config",
                    "--no-session-persistence",
                    "--output-format",
                    "json",
                    "--json-schema",
                    &schema_json,
                ]
                .into_iter()
                .map(str::to_owned)
                .collect::<Vec<_>>();
                args
            }
            Kind::Codex => {
                let schema = work.write("schema.json", schema_json.as_bytes())?;
                let mut args = vec![
                    "exec".into(),
                    // Machine output avoids duplicating the complete prompt in diagnostics.
                    "--json".into(),
                    "--ignore-user-config".into(),
                    "--ignore-rules".into(),
                    "--ephemeral".into(),
                    "--skip-git-repo-check".into(),
                    "--sandbox".into(),
                    "read-only".into(),
                    "--model".into(),
                    model,
                ];
                if let Some(effort) = self.config.reasoning_effort {
                    args.extend([
                        "-c".into(),
                        format!("model_reasoning_effort=\"{}\"", effort.as_str()),
                    ]);
                }
                args.extend([
                    "-c".into(),
                    "approval_policy=\"never\"".into(),
                    "-c".into(),
                    "features.shell_tool=false".into(),
                    "-c".into(),
                    "features.hooks=false".into(),
                    "-c".into(),
                    "features.apps=false".into(),
                    "-c".into(),
                    "features.plugins=false".into(),
                    "-c".into(),
                    "features.skill_search=false".into(),
                    "-c".into(),
                    "web_search=\"disabled\"".into(),
                    "-c".into(),
                    "mcp_servers={}".into(),
                    "-c".into(),
                    "project_doc_max_bytes=0".into(),
                    "--output-schema".into(),
                    schema.to_string_lossy().into_owned(),
                    "--output-last-message".into(),
                    work.path()
                        .join("answer.json")
                        .to_string_lossy()
                        .into_owned(),
                    "-".into(),
                ]);
                args
            }
            Kind::Command => self.config.args.clone(),
            Kind::Api => bail!("API backend is not a harness"),
        })
    }

    async fn step(
        &mut self,
        selected: &ExperienceState,
        last: Option<&Value>,
        tools: &[Value],
    ) -> Result<Action> {
        if self.selected_id != Some(selected.experience.id) {
            self.selected_id = Some(selected.experience.id);
            self.history.clear();
            self.pending.clear();
        }
        if let Some(result) = last {
            self.history
                .push(json!({"tool_results":[{"result":result}]}));
        }
        if let Some(action) = self.pending.pop_front() {
            return Ok(action);
        }
        let work = RunDir::new()?;
        self.check_capabilities(&work).await?;
        let schema = interaction::response_schema(tools, selected.experience.proposal.is_some());
        let payload = json!({
            "instructions":super::review_guidance(selected,tools),
            "experience":selected,
            "tools":super::contract::visible(tools),
            "history":self.history,
            "response_schema":schema,
            "protocol":"Return exactly one object matching response_schema. Put the first message in message. Use following_messages: [] unless you have more messages. For calls, arguments_json is an object encoded as a string.",
            "example":if super::contract::automatic(tools) {
                json!({"message":{"kind":"review","rationale":"The test filter matched zero tests despite exit 0.","changes_json":json!({"decision":"accept","evidence_index":0,"candidates":[{"key":"check-selection","kind":"pattern","situation":"Focused test command exits successfully","approach":"Confirm the intended tests actually ran before reporting success."}]}).to_string()},"following_messages":[]})
            } else {
                json!({"message":{"kind":"call","name":"prepare_review","arguments_json":json!({"expected_review_revision":selected.review_revision,"review":{"experience_id":selected.experience.id,"experience_revision":selected.revision,"reviewer":"judge","rationale":"The observation does not establish the proposed claim.","decision":"reject"}}).to_string()},"following_messages":[]})
            }
        });
        let bytes = serde_json::to_vec(&payload)?;
        let args = self.arguments(&work, &schema)?;
        let output = match process::run(&self.program, &args, work.path(), &bytes).await {
            Ok(output) => output,
            Err(error) => {
                if error
                    .downcast_ref::<process::HarnessExit>()
                    .is_some_and(|exit| {
                        super::window::refused(&exit.diagnostic)
                            || super::window::refused(&exit.output)
                    })
                {
                    return Err(error.context(super::window::TooLarge));
                }
                if let Some(limit) = classify_exit(&error) {
                    return Err(error.context(limit));
                }
                return Err(error);
            }
        };
        let reply_value = match self.config.backend {
            Kind::ClaudeCode => {
                let wrapper: Value =
                    mimir_core::json_input::value(&output.stdout).map_err(|error| {
                        SourceFailure::json("invalid Claude result", &output.stdout, error)
                    })?;
                if wrapper["is_error"] == true {
                    if let Some(message) = usage_limit_message(&wrapper) {
                        return Err(ProviderLimit { message }.into());
                    }
                    let message = wrapper["result"].as_str().unwrap_or("no detail");
                    if super::window::refused(message) {
                        return Err(super::window::TooLarge.into());
                    }
                    bail!("Claude reported failure: {message}");
                }
                if !wrapper["structured_output"].is_null() {
                    wrapper["structured_output"].clone()
                } else {
                    let result = wrapper["result"].as_str().ok_or_else(|| {
                        SourceFailure::input(
                            "invalid Claude result",
                            &[],
                            "Expected structured_output or result containing a JSON reply",
                        )
                    })?;
                    mimir_core::json_input::value(result.as_bytes()).map_err(|error| {
                        SourceFailure::json(
                            "invalid Claude structured result",
                            result.as_bytes(),
                            error,
                        )
                    })?
                }
            }
            Kind::Codex => {
                let answer = read_answer(&work.path().join("answer.json"))?;
                mimir_core::json_input::value(&answer).map_err(|error| {
                    SourceFailure::json("invalid Codex structured result", &answer, error)
                })?
            }
            Kind::Command => mimir_core::json_input::value(&output.stdout).map_err(|error| {
                SourceFailure::json("invalid command result", &output.stdout, error)
            })?,
            Kind::Api => bail!("API backend is not a harness"),
        };
        let (reply, calls) = parse_reply(reply_value)?;
        super::contract::validate(calls.iter(), selected, tools)?;
        self.history.push(json!({"assistant":reply}));
        self.pending = calls;
        self.pending
            .pop_front()
            .ok_or_else(|| anyhow!("decoded response has no message"))
    }
}

impl Backend for Harness<'_> {
    fn owns_process(&self) -> bool {
        true
    }
    fn restart(&mut self) {
        // The next turn needs full admission even if a refused batch had
        // queued reads or a follow-up question.
        self.pending.clear();
        self.selected_id = None;
    }
    fn ownership_checks(&self, first: &Action) -> Vec<super::runner::Ownership> {
        super::runner::ownership(0, first)
            .into_iter()
            .chain(
                self.pending
                    .iter()
                    .enumerate()
                    .filter_map(|(index, item)| super::runner::ownership(index + 1, item)),
            )
            .collect()
    }
    fn has_pending(&self) -> bool {
        !self.pending.is_empty()
    }
    fn next<'a>(
        &'a mut self,
        selected: &'a ExperienceState,
        last: Option<&'a Value>,
        tools: &'a [Value],
    ) -> Pin<Box<dyn Future<Output = Result<Action>> + Send + 'a>> {
        Box::pin(self.step(selected, last, tools))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::judge::state::Report;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn usage_limit_envelope_yields_the_provider_message() {
        let wrapper = json!({
            "is_error": true,
            "api_error": "usage_limit_reached",
            "api_error_status": 429,
            "result": "You've hit your 5-hour limit · resets 6:50am (America/Los_Angeles)"
        });
        assert_eq!(
            usage_limit_message(&wrapper).as_deref(),
            Some("You've hit your 5-hour limit · resets 6:50am (America/Los_Angeles)")
        );
    }

    #[test]
    fn ordinary_failures_are_not_usage_limits() {
        let wrapper = json!({
            "is_error": true,
            "api_error": "overloaded",
            "result": "The model backend is temporarily unavailable"
        });
        assert_eq!(usage_limit_message(&wrapper), None);
    }

    #[test]
    fn exit_one_envelope_with_usage_limit_is_classified() {
        // The live shape: the CLI exits 1 and prints the result envelope to
        // stdout; the harness must still classify the provider's limit.
        let envelope = r#"{"is_error":true,"api_error":"usage_limit_reached","api_error_status":429,"result":"You've hit your 5-hour limit · resets 6:50am (America/Los_Angeles)"}"#;
        let error: anyhow::Error = process::HarnessExit {
            code: Some(1),
            output: envelope.to_string(),
            diagnostic: String::new(),
        }
        .into();
        let classified = classify_exit(&error).expect("usage limit classified");
        assert_eq!(
            classified.message,
            "You've hit your 5-hour limit · resets 6:50am (America/Los_Angeles)"
        );
        let classified = error.context(classified);
        assert!(classified.downcast_ref::<ProviderLimit>().is_some());
        assert_eq!(
            classified
                .downcast_ref::<process::HarnessExit>()
                .unwrap()
                .output,
            envelope
        );
        let ordinary: anyhow::Error =
            anyhow!("harness exited with status Some(1): some shell error");
        assert!(classify_exit(&ordinary).is_none());
    }

    // An offline executable that reproduces Codex's human prompt echo and the
    // distinct Codex/Claude answer transports. It never starts an actual model.
    const FIXTURE: &str = r#"#!/usr/bin/env bash
set -eu
kind=command
json=false
answer=
model=
while [ "$#" -gt 0 ]; do
  case "$1" in
    --help)
      printf '%s\n' '--ignore-user-config --ignore-rules --ephemeral --sandbox --output-schema --output-last-message --json --skip-git-repo-check --model --config --print --restricted --tools --strict-mcp-config --mcp-config --disable-slash-commands --no-session-persistence --output-format --json-schema --permission-mode --permission-prompts --settings'
      exit 0 ;;
    exec) kind=codex ;;
    --print) kind=claude ;;
    --json) json=true ;;
    --output-format) shift; [ "$1" = json ]; json=true ;;
    --output-last-message) shift; answer=$1 ;;
    --model) shift; model=$1 ;;
  esac
  shift
done
cat > "${0}.payload"
case "$model" in
  overflow-stdout) head -c 8388609 /dev/zero; exit 0 ;;
  overflow-stderr) head -c 65537 /dev/zero >&2 ;;
esac
if [ "$(wc -c < "${0}.payload")" -gt 65536 ]; then
  reply='{"message":{"kind":"question","recipient":"user","need":"missing_fact","question":"Which check passed?","context":"The results are missing."},"following_messages":[]}'
else
  reply=$(jq -c '{message:{kind:"call",name:"experience_history",arguments_json:({id:.experience.experience.id}|tojson)},following_messages:[]}' "${0}.payload")
fi
case "$kind" in
  codex)
    if [ "$json" = false ]; then cat "${0}.payload" >&2; fi
    printf '%s\n' '{"type":"thread.started"}' '{"type":"turn.completed"}'
    printf '%s' "$reply" > "$answer" ;;
  claude)
    [ "$json" = true ]
    printf '{"is_error":false,"structured_output":%s}\n' "$reply" ;;
  command) printf '%s\n' "$reply" ;;
esac
"#;

    fn fixture(work: &RunDir) -> PathBuf {
        let program = work.write("harness-fixture", FIXTURE.as_bytes()).unwrap();
        fs::set_permissions(&program, fs::Permissions::from_mode(0o700)).unwrap();
        program
    }

    fn config(backend: &str, model: &str) -> LlmConfig {
        toml::from_str(&format!("backend = {backend:?}\nmodel = {model:?}\n")).unwrap()
    }

    fn selected() -> ExperienceState {
        serde_json::from_value(json!({
            "experience": {
                "id": Uuid::new_v4(), "project": "adapter-regression",
                "context": "large history", "action": "review",
                "outcome": "unknown", "evidence": [],
                "pattern_id": null
            },
            "revision": 1, "review_revision": 0, "reviewed_revision": 0
        }))
        .unwrap()
    }

    #[test]
    fn strict_review_contract_rejects_invalid_fields_and_mixed_turns() {
        let selected = selected();
        let tools = vec![
            json!({"name":"review_experience"}),
            json!({"name":"get_experience","inputSchema":{"required":["id"],"properties":{"id":{"type":"string"}}}}),
        ];
        let review = json!({"kind":"review","rationale":"Verified","changes_json":"{}"});
        let validate = |first: Value, more: Value| {
            let actions = interaction::decode(json!({"message":first,"following_messages":more}));
            super::super::contract::validate(actions.iter(), &selected, &tools)
        };
        validate(review.clone(), json!([])).unwrap();
        let args = super::super::contract::review_args(&selected, "Verified", &json!({}));
        assert_eq!(
            args["review"]["experience_id"],
            selected.experience.id.to_string()
        );
        assert_eq!(args["review"]["experience_revision"], selected.revision);
        assert_eq!(args["expected_review_revision"], selected.review_revision);
        assert_eq!(args["review"]["reviewer"], "mimir-judge");
        for changes in [
            "[]",
            "{",
            "{\"reviewer\":\"other\"}",
            "{\"links\":[],\"links\":[]}",
            "{\"unknown\":true}",
            "{\"feedback\":false}",
        ] {
            let err = validate(
                json!({"kind":"review","rationale":"ok","changes_json":changes}),
                json!([]),
            )
            .unwrap_err();
            assert!(err.detail.contains("changes_json"), "{err}");
        }
        for bad in [
            json!({"kind":"review","rationale":" ","changes_json":"{}"}),
            json!({"kind":"call","name":"review_experience","arguments_json":"{}"}),
            json!({"kind":"call","name":"get_experience","arguments_json":"{}"}),
            json!({"kind":"question","recipient":"user","need":"missing_fact","question":" ","context":"no fact"}),
            json!({"kind":"question","recipient":"user","need":"missing_fact","question":"Could you submit this review?","context":"Ready."}),
            json!({"kind":"obstacle","recipient":"user","reason":"Waiting","requested_remedy":"Please confirm the review was saved."}),
            json!({"kind":"obstacle","recipient":"host","reason":"ready","requested_remedy":"submit"}),
            json!({"kind":"explanation","reasoning":"ready"}),
            json!({"kind":"completion_claim","explanation":"done"}),
        ] {
            assert!(validate(bad.clone(), json!([])).is_err());
            assert!(validate(review.clone(), json!([bad])).is_err());
        }
        assert!(validate(review.clone(), json!([review])).is_err());
    }

    #[test]
    fn reject_entire_batch_before_releasing_a_valid_read() {
        let selected = selected();
        let tools = [json!({"name":"query_relevant","inputSchema":{"properties":{
            "project":{"type":"string"},"context":{"type":"string"},"limit":{"type":"integer","minimum":1}}}})];
        let read = |project: &str, limit: i64| Action::Tool {
            name: "query_relevant".into(),
            arguments: json!({"project":project,"context":"evidence","limit":limit}),
        };
        let project = &selected.experience.project;
        let first = read(project, 1);
        super::super::contract::validate([&first].into_iter(), &selected, &tools).unwrap();
        for second in [read("foreign", 1), read(project, 0), read(project, -1)] {
            let error =
                super::super::contract::validate([&first, &second].into_iter(), &selected, &tools)
                    .unwrap_err();
            assert!(error
                .detail
                .contains("following_messages[0].arguments_json"));
        }
    }

    #[tokio::test]
    async fn complete_history_is_delivered_to_every_harness() {
        for backend in ["codex", "claude-code", "command"] {
            let work = RunDir::new().unwrap();
            let program = fixture(&work);
            let config = config(backend, "offline-fixture");
            let mut harness = Harness::with_program(&config, program.to_str().unwrap());
            let selected = selected();
            let tools = vec![json!({"name": "experience_history"})];
            let action = harness.step(&selected, None, &tools).await.unwrap();
            assert!(matches!(action, Action::Tool { name, .. } if name == "experience_history"));

            let history = json!({"history": "history entry; ".repeat(5_000)});
            assert!(serde_json::to_vec(&history).unwrap().len() > 64 * 1024);
            let action = harness
                .step(&selected, Some(&history), &tools)
                .await
                .unwrap();
            assert!(matches!(action, Action::Question { .. }));
            let delivered: Value = serde_json::from_slice(
                &fs::read(work.path().join("harness-fixture.payload")).unwrap(),
            )
            .unwrap();
            assert_eq!(
                delivered["history"][1]["tool_results"][0]["result"],
                history
            );
            assert_eq!(
                delivered["response_schema"],
                interaction::response_schema(&tools, false)
            );
            assert_eq!(
                delivered["experience"]["experience"]["id"],
                selected.experience.id.to_string()
            );
            assert_eq!(delivered["tools"], json!(tools));
        }
    }

    #[tokio::test]
    async fn codex_requires_machine_output_before_sending_the_prompt() {
        let work = RunDir::new().unwrap();
        let script = FIXTURE
            .replace("--output-last-message --json", "--output-last-message")
            .replace("--json-schema", "--schema");
        let program = work.write("old-codex", script.as_bytes()).unwrap();
        fs::set_permissions(&program, fs::Permissions::from_mode(0o700)).unwrap();
        let config = config("codex", "offline-fixture");
        let mut harness = Harness::with_program(&config, program.to_str().unwrap());
        let error = match harness.step(&selected(), None, &[]).await {
            Err(error) => error,
            Ok(_) => panic!("accepted Codex without machine output"),
        };
        assert!(error
            .to_string()
            .contains("lacks required isolation or output flags"));
        assert!(!work.path().join("old-codex.payload").exists());
    }

    #[tokio::test]
    async fn diagnostic_volume_does_not_fail_valid_work() {
        for backend in ["codex", "claude-code", "command"] {
            let work = RunDir::new().unwrap();
            let program = fixture(&work);
            let mut config = config(backend, "overflow-stderr");
            if backend == "command" {
                config.args = vec!["--model".into(), config.model.clone()];
            }
            let mut harness = Harness::with_program(&config, program.to_str().unwrap());
            assert!(matches!(
                harness
                    .step(&selected(), None, &[json!({"name":"experience_history"})])
                    .await
                    .unwrap(),
                Action::Tool { .. }
            ));
        }
    }

    #[test]
    fn complete_call_array_is_queued_in_order() {
        let calls: Vec<_> = (0..65)
            .map(|n| json!({"kind":"call","name":"get_experience","arguments_json":json!({"n":n}).to_string()}))
            .collect();
        let (_, actions) =
            parse_reply(json!({"message":calls[0],"following_messages":calls[1..]})).unwrap();
        assert_eq!(actions.len(), 65);
        for (n, action) in actions.into_iter().enumerate() {
            let Action::Tool { arguments, .. } = action else {
                panic!("missing queued call")
            };
            assert_eq!(arguments["n"], n);
        }
    }

    #[test]
    fn malformed_arguments_are_a_recoverable_tool_request() {
        let (_, mut actions) = parse_reply(json!({
            "message": {"kind":"call", "name": "review_experience", "arguments_json": "{\"review\": }"}, "following_messages":[]
        }))
        .unwrap();
        let Action::RejectedTool { name, source } = actions.pop_front().unwrap() else {
            panic!("expected rejected tool call")
        };
        assert_eq!(name, "review_experience");
        assert_eq!(source.stage, "invalid agent tool arguments");
        assert!(source.detail.contains("line 1 column"));
        assert_eq!(source.excerpt, "{\"review\": }");
        let mut report = Report::new("blocked", 1, 0, 0, 1, 0);
        report.failure_source = Some(source);
        let serialized = serde_json::to_value(&report).unwrap();
        assert!(serialized["failure_source"].get("excerpt").is_none());
    }
}
