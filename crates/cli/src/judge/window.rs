//! Mimir.JudgeRevisionPolicy.EvidenceWindow. Only admitted reads enter this cache.
use serde_json::{json, Value};

const INLINE: usize = 16384;
const PAGE: usize = 4096;

pub(super) const READ: &str = "read_evidence_page";

#[derive(Default)]
pub(super) struct Window(Vec<Paged>);

struct Paged {
    text: String,
    starts: Vec<usize>,
}

impl Window {
    pub fn offer(&self, tools: &[Value]) -> Vec<Value> {
        let mut available = tools.to_vec();
        if !self.0.is_empty() {
            available.push(json!({"name":READ,
              "description":"Read a zero-based page of a prior partial JSON result in this attempt. Read only relevant pages. Prefer narrower searches.",
              "inputSchema":{"type":"object","additionalProperties":false,"required":["result","page"],
              "properties":{"result":{"type":"integer","minimum":0},"page":{"type":"integer","minimum":0}}}}));
        }
        available
    }

    pub fn present(&mut self, value: Value) -> anyhow::Result<Value> {
        let text = serde_json::to_string(&value)?;
        if text.len() <= INLINE {
            return Ok(value);
        }
        let result = self.0.len();
        let starts = text.char_indices().step_by(PAGE).map(|(i, _)| i).collect();
        self.0.push(Paged { text, starts });
        Ok(self.page(result, 0))
    }

    pub fn read(&self, args: &Value) -> Value {
        let index = |key: &str| args[key].as_u64().and_then(|n| usize::try_from(n).ok());
        match (index("result"), index("page")) {
            (Some(result), Some(page)) => self.page(result, page),
            _ => json!({"error":"Use nonnegative result and page numbers."}),
        }
    }

    fn page(&self, result: usize, page: usize) -> Value {
        let Some(Paged { text, starts }) = self.0.get(result) else {
            return json!({"error":"Unknown result in this attempt."});
        };
        let pages = starts.len();
        if page >= pages {
            return json!({"error":"Page outside result.","pages":pages});
        }
        let fragment = &text[starts[page]..starts.get(page + 1).copied().unwrap_or(text.len())];
        json!({"partial":true,"result":result,"page":page,"pages":pages,"json_fragment":fragment,
           "guidance":"This is only a fragment. Do not infer absence. Use read_evidence_page for relevant sections or narrow your query. Review when evidence suffices."})
    }
}

#[derive(Debug)]
pub(super) struct TooLarge;
impl std::fmt::Display for TooLarge {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("The judge request exceeded the input size limit. Review the source directly or retry with narrower evidence reads.")
    }
}
impl std::error::Error for TooLarge {}

fn size_code(text: &str) -> bool {
    matches!(text, "input_too_large" | "context_length_exceeded")
}

fn diagnostic(text: &str) -> bool {
    let text = text.trim().to_ascii_lowercase();
    let text = text.strip_suffix('.').unwrap_or(&text);
    size_code(text)
        || matches!(
            text,
            "input exceeds the maximum length"
                | "prompt is too long"
                | "maximum context length exceeded"
        )
}

pub(super) fn refused(message: &str) -> bool {
    if diagnostic(message) {
        return true;
    }
    let Ok(value) = mimir_core::json_input::value(message.as_bytes()) else {
        return false;
    };
    let error = value.get("error").unwrap_or(&value);
    if let Some(code) = error
        .get("code")
        .filter(|v| !v.is_null())
        .or_else(|| error.get("type"))
    {
        return code
            .as_str()
            .is_some_and(|s| size_code(&s.trim().to_ascii_lowercase()));
    }
    if value["is_error"] == true {
        return value["result"].as_str().is_some_and(diagnostic);
    }
    error
        .get("message")
        .and_then(Value::as_str)
        .or_else(|| value.get("error").and_then(Value::as_str))
        .is_some_and(diagnostic)
}

pub(super) fn evidence(tool: &str, value: &Value) -> bool {
    !matches!(tool, "review_experience" | READ | "prepare_review")
        && !matches!(
            value["status"].as_str(),
            Some("needs_correction" | "needs_input" | "error")
        )
        && value.get("error").is_none()
}

pub(super) fn restored(transcript: &Value) -> bool {
    let Some((last, earlier)) = transcript["events"]
        .as_array()
        .and_then(|events| events.split_last())
    else {
        return false;
    };
    let process = &last["detail"]["process"];
    last["kind"] == "model_error"
        && ["stderr", "stdout"]
            .iter()
            .any(|k| process[k].as_str().is_some_and(refused))
        && earlier.iter().any(|e| {
            e["kind"] == "tool_result"
                && e["tool"]
                    .as_str()
                    .is_some_and(|name| evidence(name, &e["detail"]))
                && e["detail"].to_string().len() > INLINE
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_explicit_size_failures_change_recovery() {
        for s in [
            "network unavailable, maximum context length was not exceeded",
            "example: input_too_large",
            r#"{"error":{"code":"auth","message":"prompt is too long"}}"#,
            r#"{"request":{"code":"context_length_exceeded"}}"#,
        ] {
            assert!(!refused(s), "{s}");
        }
        assert!(refused(r#"{"error":{"code":"context_length_exceeded"}}"#));
        assert!(refused(" Prompt is too long.\n"));
        for status in ["needs_input", "needs_correction", "error"] {
            let value = json!({"status":status,"data":"x".repeat(INLINE)});
            assert!(!evidence("query_document", &value));
            assert!(!restored(
                &json!({"events":[{"kind":"tool_result","tool":"query_document","detail":value},
                {"kind":"model_error","detail":{"process":{"stderr":"input_too_large"}}}]})
            ));
        }
    }

    #[test]
    fn full_unicode_evidence_can_be_reassembled_only_inside_its_attempt() {
        let mut window = Window::default();
        let small = json!("x".repeat(INLINE - 2));
        assert_eq!(window.present(small.clone()).unwrap(), small);
        assert!(window.offer(&[]).is_empty());
        let source = json!([{"content":"🦀a".repeat(1200000)}]);
        let first = window.present(source.clone()).unwrap();
        assert_eq!(window.offer(&[])[0]["name"], READ);
        assert!(first["pages"].as_u64().unwrap() > 1);
        let mut rebuilt = String::new();
        for i in 0..first["pages"].as_u64().unwrap() {
            let args = json!({"result":0,"page":i});
            let part = window.read(&args);
            rebuilt.push_str(part["json_fragment"].as_str().unwrap());
            if i == 0 {
                assert_eq!(part, first);
                assert!(Window::default().read(&args)["error"].is_string());
            }
        }
        assert_eq!(rebuilt, source.to_string());
        assert!(window.read(&json!({"result":0,"page":u64::MAX}))["error"].is_string());
    }

    #[test]
    fn only_terminal_input_refusals_after_large_reads_are_recoverable() {
        let mut record = json!({"events":[
          {"kind":"tool_result","tool":"query_document","detail":"x".repeat(INLINE)},
          {"kind":"model_error","detail":{"process":{"stderr":"Input exceeds the maximum length"}}}]});
        assert!(restored(&record));
        record["events"][1]["detail"]["process"]["stderr"] = json!("authentication failed");
        assert!(!restored(&record));
        record["events"][1]["detail"]["process"]["stdout"] = json!("context_length_exceeded");
        assert!(restored(&record));
        record["events"][0]["detail"] = json!("short");
        assert!(!restored(&record));
    }
}
