use serde_json::Value;

// Preserve the request's meaning: repeated fields are ambiguous and must be
// corrected before dispatch, including inside a review or candidate object.
pub struct RequestJson(pub Value);

// Keep encounter order from this same parse. A sorted JSON map cannot
// identify the first unknown tool argument. No order metadata is stored.
pub struct OrderedRequest {
    pub value: Value,
    pub argument_order: Vec<String>,
    pub order: FieldOrder,
}

/// Object names and children in encounter order. Array children have
/// indices but no names. Scalar values carry no order information.
#[derive(Default)]
pub struct FieldOrder {
    pub keys: Vec<String>,
    children: Vec<FieldOrder>,
}

impl FieldOrder {
    pub fn field(&self, name: &str) -> Option<&Self> {
        self.keys
            .iter()
            .position(|key| key == name)
            .and_then(|i| self.index(i))
    }
    pub fn index(&self, i: usize) -> Option<&Self> {
        self.children.get(i)
    }
    pub fn arguments(&self) -> Option<&Self> {
        self.field("params")?.field("arguments")
    }
}

impl OrderedRequest {
    fn leaf(value: Value) -> Self {
        Self {
            value,
            argument_order: Vec::new(),
            order: FieldOrder::default(),
        }
    }
}

impl<'de> serde::Deserialize<'de> for RequestJson {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        OrderedRequest::deserialize(deserializer).map(|request| Self(request.value))
    }
}

impl<'de> serde::Deserialize<'de> for OrderedRequest {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = OrderedRequest;
            fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.write_str("JSON with each object field supplied once")
            }
            fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
                Ok(OrderedRequest::leaf(Value::Null))
            }
            fn visit_bool<E: serde::de::Error>(self, value: bool) -> Result<Self::Value, E> {
                Ok(OrderedRequest::leaf(Value::Bool(value)))
            }
            fn visit_i64<E: serde::de::Error>(self, value: i64) -> Result<Self::Value, E> {
                Ok(OrderedRequest::leaf(value.into()))
            }
            fn visit_u64<E: serde::de::Error>(self, value: u64) -> Result<Self::Value, E> {
                Ok(OrderedRequest::leaf(value.into()))
            }
            fn visit_f64<E: serde::de::Error>(self, value: f64) -> Result<Self::Value, E> {
                serde_json::Number::from_f64(value)
                    .map(|number| OrderedRequest::leaf(Value::Number(number)))
                    .ok_or_else(|| E::custom("JSON numbers must be finite"))
            }
            fn visit_str<E: serde::de::Error>(self, value: &str) -> Result<Self::Value, E> {
                Ok(OrderedRequest::leaf(Value::String(value.into())))
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                mut sequence: A,
            ) -> Result<Self::Value, A::Error> {
                let mut values = Vec::new();
                let mut result = OrderedRequest::leaf(Value::Null);
                while let Some(child) = sequence.next_element::<OrderedRequest>()? {
                    values.push(child.value);
                    result.order.children.push(child.order);
                }
                result.value = Value::Array(values);
                Ok(result)
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut object: A,
            ) -> Result<Self::Value, A::Error> {
                let mut values = serde_json::Map::new();
                let mut order = OrderedRequest::leaf(Value::Null);
                while let Some(key) = object.next_key::<String>()? {
                    if values.contains_key(&key) {
                        return Err(serde::de::Error::custom(format!("Field '{key}' was supplied more than once. Keep one intended value and resubmit")));
                    }
                    let child: OrderedRequest = object.next_value()?;
                    order.order.keys.push(key.clone());
                    order.order.children.push(child.order);
                    values.insert(key, child.value);
                }
                if let Some(arguments) = order.order.arguments() {
                    order.argument_order = arguments.keys.clone();
                }
                order.value = Value::Object(values);
                Ok(order)
            }
        }
        deserializer.deserialize_any(Visitor)
    }
}

pub fn value(bytes: &[u8]) -> Result<Value, serde_json::Error> {
    serde_json::from_slice::<RequestJson>(bytes).map(|RequestJson(value)| value)
}

/// Mimir.LearningWire admits records by name, even inside repeated fields.
/// Serde can otherwise interpret a JSON array as a struct in field order.
pub fn require_named_records(root: &str, value: &Value) -> Result<(), crate::validation::Refusal> {
    use crate::validation::{Code, Refusal, Segment};
    fn record(raw: &Value, path: &mut Vec<Segment>) -> Result<(), Refusal> {
        let Some(fields) = raw.as_object() else {
            return Err(Refusal::invalid(
                Code::MalformedInput,
                path.clone(),
                "expected an object",
            ));
        };
        for (name, field) in fields {
            match name.as_str() {
                "learning_items" | "source_records" | "predictions" | "feedback" | "links"
                | "candidates" | "candidate_feedback" | "candidate_links" | "assessments"
                | "extracted_items" | "source_coverage" => {
                    if let Some(items) = field.as_array() {
                        path.push(Segment::Key(name.clone()));
                        for (index, item) in items.iter().enumerate() {
                            path.push(Segment::Index(index));
                            record(item, path)?;
                            path.pop();
                        }
                        path.pop();
                    }
                }
                "target" | "from" | "to" | "correctness" | "usefulness" => {
                    path.push(Segment::Key(name.clone()));
                    record(field, path)?;
                    path.pop();
                }
                _ => {}
            }
        }
        Ok(())
    }
    record(value, &mut vec![Segment::Key(root.to_owned())])
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn repeated_fields_are_rejected_before_their_meaning_is_lost() {
        for input in [
            r#"{"kind":"question","kind":"completion_claim"}"#,
            r#"{"message":{"kind":"question","recipient":"user","recipient":"host"}}"#,
        ] {
            assert!(value(input.as_bytes())
                .unwrap_err()
                .to_string()
                .contains("supplied more than once"));
        }
        let input = br#"{"message":{"kind":"explanation","reasoning":"still investigating"}}"#;
        assert_eq!(
            value(input).unwrap()["message"]["reasoning"],
            "still investigating"
        );
    }
}
