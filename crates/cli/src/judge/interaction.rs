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
    ($($variant:ident => $kind:literal, $instruction:literal { $($field:ident : $ty:ty),* };)*) => {
        #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
        #[serde(tag = "kind", deny_unknown_fields)]
        pub enum Message {
            $(#[serde(rename = $kind)] $variant { $($field: $ty),* },)*
        }
        pub fn message_schema() -> Value {
            let branches = vec![$({
                let mut properties = serde_json::Map::new();
                properties.insert("kind".into(), json!({"type":"string","enum":[$kind]}));
                $(properties.insert(stringify!($field).into(), <$ty as FieldSchema>::schema());)*
                let required = vec!["kind", $(stringify!($field)),*];
                json!({"type":"object","additionalProperties":false,
                    "properties":properties,"required":required})
            }),*];
            json!({"type":"object", "anyOf":branches})
        }
        pub fn instructions() -> Vec<&'static str> { vec![$($instruction),*] }
    }
}
messages! {
    Call => "call", "Request tools using call with name and arguments_json. The application executes the call and returns its result." { name: String, arguments_json: String };
    Question => "question", "When information or a decision is needed, send question with its context and recipient. The application obtains an answer and returns it." { recipient: Audience, question: String, context: String };
    Explanation => "explanation", "Use explanation to communicate reasoning. An explanation keeps the investigation open." { reasoning: String };
    Obstacle => "obstacle", "Use obstacle to explain what prevents progress, who can address it, and the requested remedy. The application owns the continuation." { recipient: Audience, reason: String, requested_remedy: String };
    CompletionClaim => "completion_claim", "Use completion_claim to explain why the task is finished. The application checks its completion condition." { explanation: String };
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Response<M = Message> {
    pub message: M,
    pub following_messages: Vec<M>,
}

pub fn schema() -> Value {
    json!({"type":"object","additionalProperties":false,
    "required":["message","following_messages"],"properties":{
        "message":message_schema(),
        "following_messages":{"type":"array","items":message_schema()}
    }})
}

impl Message {
    pub fn into_action(self) -> Action {
        match self {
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
                question,
                context,
            } => Action::Question {
                recipient,
                question,
                context,
            },
            Self::Explanation { reasoning } => Action::Explanation { reasoning },
            Self::Obstacle {
                recipient,
                reason,
                requested_remedy,
            } => Action::Obstacle {
                recipient,
                reason,
                requested_remedy,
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
        let actions = decode(json!({"message":{"kind":"question","recipient":"user",
            "question":"Which document supports this?","context":context},
            "following_messages":[{"kind":"explanation","reasoning":"Still investigating"},
                {"kind":"completion_claim","explanation":"Saved the review"}]}));
        assert!(
            matches!(&actions[0], Action::Question { context: actual, .. } if *actual == context)
        );
        assert!(matches!(&actions[1], Action::Explanation { .. }));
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
            "following_messages":[{"kind":"question","recipient":"user","context":"Need support"}]}),
        );
        assert_eq!(actions.len(), 1);
        assert!(matches!(&actions[0], Action::RejectedMessage { source }
            if source.detail.contains("following_messages[0]") && source.detail.contains("question")
                && source.excerpt.contains("review_experience")));
    }
}
