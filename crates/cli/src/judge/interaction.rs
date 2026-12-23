//! The conversation envelope shared by every judge transport.
//! Keep the declaration in correspondence with Mimir.AgentInteraction.
use super::{runner::Action, state::SourceFailure};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::VecDeque;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Audience {
    Host,
    User,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Need {
    MissingFact,
    Decision,
}

impl Need {
    pub fn direct(self, text: &str) -> bool {
        let openings: &[&str] = match self {
            Self::MissingFact => &["Which ", "What ", "When ", "Where ", "Who ", "Why ", "Did "],
            Self::Decision => &["Which ", "What ", "Should ", "Would you like "],
        };
        text.trim().strip_suffix('?').is_some_and(|body| {
            openings.iter().any(|prefix| {
                body.strip_prefix(prefix)
                    .is_some_and(|subject| !subject.trim().is_empty() && !subject.contains('?'))
            })
        })
    }
}

// Only persisted dialogue predating this protocol can omit the declaration.
impl FieldSchema for Option<Need> {
    fn schema() -> Value {
        json!({"type":"string","enum":["missing_fact","decision"]})
    }
}

trait FieldSchema {
    fn schema() -> Value;
}
impl FieldSchema for String {
    fn schema() -> Value {
        json!({"type":"string"})
    }
}
impl FieldSchema for Audience {
    fn schema() -> Value {
        json!({"type":"string","enum":["host","user"]})
    }
}

// The fields, required keys, tags, schema and typed decoder have one source.
macro_rules! messages {
    ($($variant:ident => $kind:literal, $instruction:literal { $($(#[$attr:meta])* $field:ident : $ty:ty),* };)*) => {
        #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
        #[serde(tag = "kind", deny_unknown_fields)]
        pub enum Message {
            $(#[serde(rename = $kind)] $variant { $($(#[$attr])* $field: $ty),* },)*
        }
        pub fn message_schema() -> Value {
            let branches = vec![$({
                let mut properties = serde_json::Map::new();
                properties.insert("kind".into(), json!({"type":"string","enum":[$kind],"description":$instruction}));
                $(properties.insert(stringify!($field).into(), <$ty as FieldSchema>::schema());)*
                let required = vec!["kind", $(stringify!($field)),*];
                json!({"type":"object","additionalProperties":false,
                    "properties":properties,"required":required})
            }),*];
            json!({"type":"object", "anyOf":branches})
        }
    }
}
messages! {
    Review => "review", "Return kind review with a nonblank rationale and changes_json containing one object encoded as text. Check credibility, scope and prior knowledge. Choose exactly one decision. For independent success or failure using the recorded pattern_id choose reinforce with evidence_index only. Never create a pattern for a linked use. For accept include one genuinely new candidate, for confirm or contradict one weighted existing-belief feedback entry. Cite evidence_index starting at zero for any change. For reject or duplicate send only decision. Mimir supplies identity and revisions. Send reads separately. Never ask a follow-up question." { rationale: String, changes_json: String };
    Call => "call", "Use call for evidence reads only. Give name and arguments_json. Do not request a save." { name: String, arguments_json: String };
    Question => "question", "Set need to missing_fact or decision. Use Which, What, When, Where, Who, Why or Did for a missing fact. Use Which, What, Should or Would you like for a decision. Ask one direct question ending in ? and explain why the answer matters in context." { recipient: Audience, #[serde(default,skip_serializing_if="Option::is_none")] need: Option<Need>, question: String, context: String };
    Explanation => "explanation", "Put the explanation in rationale. A progress message is invalid." { reasoning: String };
    Obstacle => "obstacle", "Obstacles are historical records only. Return a finding or identify the missing input in a question." { recipient: Audience, reason: String, requested_remedy: String };
    CompletionClaim => "completion_claim", "A completion claim cannot replace the finding." { explanation: String };
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Response<M = Message> {
    pub message: M,
    pub following_messages: Vec<M>,
}

fn schema() -> Value {
    json!({"type":"object","additionalProperties":false,
    "required":["message","following_messages"],"properties":{
        "message":message_schema(),
        "following_messages":{"type":"array","items":message_schema()}
    }})
}

pub fn response_schema(tools: &[Value], structured: bool) -> Value {
    let mut result = schema();
    let names: Vec<_> = super::contract::visible(tools)
        .into_iter()
        .filter_map(|t| t["name"].as_str())
        .collect();
    let mut choices = message_schema();
    choices["anyOf"]
        .as_array_mut()
        .expect("message alternatives")
        .retain_mut(|v| match v["properties"]["kind"]["enum"][0].as_str() {
            Some("review") => super::contract::automatic(tools),
            Some("call") if !names.is_empty() => {
                v["properties"]["name"]["enum"] = json!(names);
                true
            }
            Some("question") if !structured => {
                v["properties"]["recipient"]["enum"] = json!(["user"]);
                true
            }
            _ => false,
        });
    result["properties"]["message"] = choices.clone();
    let automatic = super::contract::automatic(tools);
    choices["anyOf"].as_array_mut().unwrap().retain(|branch| {
        match branch["properties"]["kind"]["enum"][0].as_str() {
            Some("call") => true,
            Some("question") => automatic,
            _ => false,
        }
    });
    result["properties"]["following_messages"]["items"] = choices;
    result
}

impl Message {
    pub fn into_action(self) -> Action {
        match self {
            Self::Review {
                rationale,
                changes_json,
            } => match mimir_core::json_input::value(changes_json.as_bytes()) {
                Ok(changes) => Action::Review { rationale, changes },
                Err(error) => Action::RejectedMessage {
                    source: SourceFailure::json("changes_json", changes_json.as_bytes(), error),
                },
            },
            Self::Call {
                name,
                arguments_json,
            } => match mimir_core::json_input::value(arguments_json.as_bytes()) {
                Ok(arguments) => Action::Tool { name, arguments },
                Err(error) => Action::RejectedTool {
                    name,
                    source: SourceFailure::json(
                        "invalid agent tool arguments",
                        arguments_json.as_bytes(),
                        error,
                    ),
                },
            },
            Self::Question {
                recipient,
                need,
                question,
                context,
            } => Action::Question {
                recipient,
                need,
                question,
                context,
            },
            Self::Explanation { .. } => Action::RejectedMessage {
                source: SourceFailure::input("kind", &[], "explanation is historical only. Return the finding or a specific user question."),
            },
            Self::Obstacle { .. } => Action::RejectedMessage {
                source: SourceFailure::input("kind", &[], "obstacle is historical only. Return a finding or a specific user question."),
            },
            Self::CompletionClaim { explanation } => Action::CompletionClaim { explanation },
        }
    }
}

pub fn decode(value: Value) -> VecDeque<Action> {
    match serde_json::from_value::<Response<Value>>(value.clone()) {
        Ok(response) => {
            let messages =
                std::iter::once(("message".into(), response.message))
                    .chain(
                        response.following_messages.into_iter().enumerate().map(
                            |(index, message)| (format!("following_messages[{index}]"), message),
                        ),
                    )
                    .map(|(path, value)| message_at(value, &path))
                    .collect::<Result<Vec<_>, _>>();
            match messages {
                Ok(messages) => messages.into_iter().map(Message::into_action).collect(),
                Err(mut source) => {
                    source.excerpt = value.to_string();
                    VecDeque::from([Action::RejectedMessage { source }])
                }
            }
        }
        Err(error) => VecDeque::from([Action::RejectedMessage {
            source: SourceFailure::json(
                "invalid agent message",
                value.to_string().as_bytes(),
                error,
            ),
        }]),
    }
}

/// A native API tool transports one message; batches use native call order.
pub const FUNCTION: &str = "mimir_interaction";

pub fn native_action(arguments: Value) -> Action {
    match message_at(arguments, "message") {
        Ok(message) => message.into_action(),
        Err(source) => Action::RejectedMessage { source },
    }
}

fn message_at(value: Value, path: &str) -> Result<Message, SourceFailure> {
    serde_json::from_value(value.clone()).map_err(|error| {
        let mut failure =
            SourceFailure::json("invalid agent message", value.to_string().as_bytes(), error);
        failure.detail = format!("At {path}: {}", failure.detail);
        failure
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_kind_is_correction_and_never_completion() {
        let actions = decode(json!({"message":{},"following_messages":[]}));
        assert!(
            matches!(&actions[0], Action::RejectedMessage { source } if source.detail.contains("kind"))
        );
        assert!(matches!(
            decode(json!({"calls":[]}))[0],
            Action::RejectedMessage { .. }
        ));
    }

    #[test]
    fn message_order_and_complete_question_are_preserved() {
        let context = "support missing, ask for a document\n".repeat(70_000);
        let actions = decode(
            json!({"message":{"kind":"question","recipient":"user","need":"missing_fact",
            "question":"Which document supports this?","context":context},
            "following_messages":[{"kind":"explanation","reasoning":"Still investigating"},
                {"kind":"completion_claim","explanation":"Saved the review"}]}),
        );
        assert!(
            matches!(&actions[0], Action::Question { context: actual, .. } if *actual == context)
        );
        assert!(matches!(&actions[1], Action::RejectedMessage { .. }));
        assert!(matches!(&actions[2], Action::CompletionClaim { .. }));
    }

    #[test]
    fn wrong_recipient_or_unknown_field_cannot_supply_an_answer() {
        for message in [
            json!({"kind":"question","recipient":"nobody","question":"?","context":""}),
            json!({"kind":"completion_claim","explanation":"ok","saved":true}),
        ] {
            assert!(matches!(
                native_action(message),
                Action::RejectedMessage { .. }
            ));
        }
    }

    #[test]
    fn malformed_following_message_is_located_before_any_call_is_dispatched() {
        let actions = decode(
            json!({"message":{"kind":"call","name":"review_experience","arguments_json":"{}"},
            "following_messages":[{"kind":"question","recipient":"user","need":"missing_fact","context":"Need support"}]}),
        );
        assert_eq!(actions.len(), 1);
        assert!(matches!(&actions[0], Action::RejectedMessage { source }
            if source.detail.contains("following_messages[0]") && source.detail.contains("question")
                && source.excerpt.contains("review_experience")));
    }
}
