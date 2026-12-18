//! Stdio revision selection and framing. See Mimir.McpEnvelope.Protocol.
use super::{
    agent_json_text, call_ordered_tool, encode_tool_result, err_response, ok_response, tools_list,
    transport, Config, FieldOrder, MimirService, OrderedRequest, Refusal, UnknownTool,
};
use anyhow::Result;
use mimir_core::db::ConnectionTasks;
use serde_json::{json, Value};

const CURRENT: &str = "2026-07-28";
const NOVEMBER: &str = "2025-11-25";
const MARCH: &str = "2025-03-26";
const VERSIONS: [&str; 5] = [CURRENT, NOVEMBER, "2025-06-18", MARCH, "2024-11-05"];
const VERSION: &str = "io.modelcontextprotocol/protocolVersion";
const CAPABILITIES: &str = "io.modelcontextprotocol/clientCapabilities";
const INFO: &str = "io.modelcontextprotocol/clientInfo";

#[derive(Clone, Copy)]
enum Session {
    Fresh,
    PerRequest,
    Waiting(&'static str),
    Ready(&'static str),
}

#[derive(Clone, Copy, PartialEq)]
enum Wire {
    Script,
    Legacy(&'static str),
    Current,
}

fn info(v: &Value) -> bool {
    v["name"].is_string() && v["version"].is_string()
}

fn invalid(id: &Value, message: &str) -> Value {
    err_response(id, -32602, message)
}

fn cacheable(mut result: Value) -> Value {
    result["resultType"] = json!("complete");
    result["cacheScope"] = json!("private");
    result["ttlMs"] = json!(0);
    result
}

enum Action {
    Respond(Value),
    Invoke(Wire),
    Ignore,
}

impl Session {
    fn admit(&mut self, request: &Value, params: &Value) -> Action {
        use Action::{Ignore, Invoke, Respond};
        let id = &request["id"];
        let Some(method) = request["method"]
            .as_str()
            .filter(|_| request["jsonrpc"] == "2.0")
        else {
            return Respond(err_response(
                id,
                -32600,
                "Supply jsonrpc 2.0 and a string method. No tool was executed.",
            ));
        };
        if request.get("id").is_none() && method.starts_with("notifications/") {
            if let (Self::Waiting(version), "notifications/initialized") = (*self, method) {
                *self = Self::Ready(version);
            }
            return Ignore;
        }
        if !(id.is_string() || id.is_i64() || id.is_u64()) {
            return Respond(err_response(
                &Value::Null,
                -32600,
                "Supply a string or integer request ID. No tool was executed.",
            ));
        }
        if !params.is_object() || params.get("_meta").is_some_and(|m| !m.is_object()) {
            return Respond(invalid(
                id,
                "Use an object for params and for _meta when supplied.",
            ));
        }
        let meta = &params["_meta"];
        let wire = if let Some(version) = meta.get(VERSION) {
            let Some(t) = version.as_str() else {
                return Respond(invalid(id, "Supply a string protocol version."));
            };
            if t != CURRENT {
                let mut error = err_response(id, -32022, "Unsupported protocol version. Use per-request metadata for 2026-07-28 or initialize for older revisions.");
                error["error"]["data"] = json!({"requested":t,"supported":VERSIONS});
                return Respond(error);
            }
            if !meta[CAPABILITIES].is_object() || meta.get(INFO).is_some_and(|i| !info(i)) {
                return Respond(invalid(id, "Supply clientCapabilities and, if present, clientInfo with a name and version."));
            }
            Wire::Current
        } else {
            if meta.get(CAPABILITIES).is_some()
                || meta.get(INFO).is_some()
                || method == "server/discover"
            {
                return Respond(invalid(id, "Supply io.modelcontextprotocol/protocolVersion and io.modelcontextprotocol/clientCapabilities in params._meta."));
            }
            match method {
                "initialize" => {
                    let Some(offered) = params["protocolVersion"].as_str().filter(|_| {
                        params["capabilities"].is_object() && info(&params["clientInfo"])
                    }) else {
                        return Respond(invalid(id, "Supply protocolVersion, capabilities and clientInfo with a name and version."));
                    };
                    if matches!(self, Self::Waiting(_) | Self::Ready(_)) {
                        return Respond(err_response(id, -32600, "Already initialized. Start a new process to change the legacy revision."));
                    }
                    let version = VERSIONS[1..]
                        .iter()
                        .copied()
                        .find(|v| *v == offered)
                        .unwrap_or(NOVEMBER);
                    *self = Self::Waiting(version);
                    return Respond(ok_response(
                        id,
                        json!({"protocolVersion":version,"capabilities":{"tools":{}},"serverInfo":{"name":"mimir","version":env!("CARGO_PKG_VERSION")}}),
                    ));
                }
                "ping" => return Respond(ok_response(id, json!({}))),
                _ => match *self {
                    Self::Fresh => Wire::Script,
                    Self::Ready(v) => Wire::Legacy(v),
                    Self::Waiting(_) => {
                        return Respond(err_response(
                            id,
                            -32600,
                            "Send notifications/initialized before using tools.",
                        ))
                    }
                    Self::PerRequest => {
                        return Respond(invalid(id, "Supply protocol metadata on each request."))
                    }
                },
            }
        };
        let action = match method {
            "server/discover" => {
                let result = json!({
                    "capabilities": {"tools": {}},
                    "supportedVersions": VERSIONS
                });
                Respond(ok_response(id, cacheable(result)))
            }
            "tools/list" => {
                if params.get("cursor").is_some() {
                    return Respond(invalid(id, "No further page is available. Omit cursor."));
                }
                let page = json!({ "tools": tools_list() });
                let result = if wire == Wire::Current { cacheable(page) } else { page };
                Respond(ok_response(id, result))
            }
            "tools/call" => {
                if wire != Wire::Script && (!params["name"].is_string()
                    || params.get("arguments").is_some_and(|v| !v.is_object())) {
                    return Respond(invalid(id, "Supply a tool name and an optional arguments object."));
                }
                Invoke(wire)
            }
            _ => return Respond(err_response(
                id, -32601,
                "Method not found. Use a supported MCP method; ask the user if the intended method is unclear.",
            )),
        };
        if wire == Wire::Current && matches!(self, Self::Fresh) {
            *self = Self::PerRequest
        }
        action
    }
}

pub(super) struct Server<'a> {
    session: Session,
    cfg: &'a Config,
    service: Option<MimirService>,
    connections: &'a ConnectionTasks,
    channel: &'a transport::ReplyChannel,
    pub(super) requests: transport::Requests<tokio::io::Stdin>,
}

pub(super) enum Frame {
    Send(Value),
    Silent,
    Closed,
}

impl<'a> Server<'a> {
    pub(super) fn new(
        cfg: &'a Config,
        connections: &'a ConnectionTasks,
        channel: &'a transport::ReplyChannel,
    ) -> Self {
        Self {
            session: Session::Fresh,
            cfg,
            service: None,
            connections,
            channel,
            requests: transport::Requests::new(tokio::io::stdin()),
        }
    }

    pub(super) async fn frame(&mut self, raw: OrderedRequest) -> Result<Frame> {
        let Value::Array(items) = &raw.value else {
            return self.one(&raw.value, &raw.order).await;
        };
        if !matches!(self.session, Session::Ready(MARCH)) || items.is_empty() {
            return Ok(Frame::Send(err_response(
                &Value::Null,
                -32600,
                "Only 2025-03-26 accepts a nonempty batch after initialization.",
            )));
        }
        let mut replies = Vec::new();
        for (i, item) in items.iter().enumerate() {
            match self
                .one(
                    item,
                    raw.order
                        .index(i)
                        .expect("array order recorded during decoding"),
                )
                .await?
            {
                Frame::Send(v) => replies.push(v),
                Frame::Silent => (),
                Frame::Closed => return Ok(Frame::Closed),
            }
        }
        Ok(if replies.is_empty() {
            Frame::Silent
        } else {
            Frame::Send(Value::Array(replies))
        })
    }

    async fn one(&mut self, request: &Value, order: &FieldOrder) -> Result<Frame> {
        let empty = json!({});
        let params = request.get("params").unwrap_or(&empty);
        let wire = match self.session.admit(request, params) {
            Action::Ignore => return Ok(Frame::Silent),
            Action::Respond(v) => return Ok(Frame::Send(v)),
            Action::Invoke(w) => w,
        };
        let id = &request["id"];
        let name = params["name"].as_str().unwrap_or("");
        let args = params.get("arguments").unwrap_or(&empty);
        match self
            .requests
            .run(
                id,
                self.connections,
                call_ordered_tool(&mut self.service, self.cfg, name, args, order.arguments()),
                self.channel.closed(),
            )
            .await
        {
            transport::Outcome::Completed(result) => {
                Ok(Frame::Send(wire.tool_reply(id, name, result)?))
            }
            transport::Outcome::Cancelled(_) => {
                self.service = None;
                Ok(Frame::Silent)
            }
            transport::Outcome::Closed(_, error) => {
                if let Some(error) = error {
                    tracing::warn!(%error,"Client transport failed; owned work stopped");
                }
                Ok(Frame::Closed)
            }
        }
    }
}

impl Wire {
    fn tool_reply(self, id: &Value, tool_name: &str, result: Result<Value>) -> Result<Value> {
        let (text, failed) = match result {
            Ok(v) => encode_tool_result(tool_name, &v)?,
            Err(e) => {
                let reply = if let Some(tool) = e.downcast_ref::<UnknownTool>() {
                    json!({
                        "status": "needs_correction",
                        "tool": tool.0,
                        "reason": "This tool name is not available.",
                        "next_action": "Call tools/list and retry with the intended name. Ask the user if the intent is unclear."
                    })
                } else if let Some(refusal) = e.downcast_ref::<Refusal>() {
                    json!({
                        "status": "needs_correction",
                        "path": refusal.fault.path,
                        "fault": refusal.fault,
                        "reason": refusal.fault.message,
                        "next_action": "Correct the request using the reason and path, then retry. Consult the tool schema or ask the user if the intended value is unclear."
                    })
                } else {
                    json!({"status":"needs_input", "reason":format!("{e:#}"),
                                "next_action":"Explain this problem to the user and resolve the reported prerequisite before restarting the original request. Do not report the request as completed.", "interaction":"ask_user"})
                };
                if self != Self::Script
                    && (e.is::<UnknownTool>()
                        || (e.is::<Refusal>()
                            && !matches!(self, Self::Current | Self::Legacy(NOVEMBER))))
                {
                    let mut response = invalid(
                        id,
                        reply["reason"]
                            .as_str()
                            .unwrap_or("Invalid tool arguments."),
                    );
                    response["error"]["data"] = reply;
                    return Ok(response);
                }
                (agent_json_text(&reply)?, true)
            }
        };
        let mut result = json!({"content":[{"type":"text","text":text}]});
        if self == Self::Current {
            result["resultType"] = json!("complete");
        }
        if failed && self != Self::Script {
            result["isError"] = json!(true);
        }
        Ok(ok_response(id, result))
    }
}
