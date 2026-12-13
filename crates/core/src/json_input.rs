use serde_json::Value;

// Preserve the request's meaning: repeated fields are ambiguous and must be
// corrected before dispatch, including inside a review or candidate object.
pub struct RequestJson(pub Value);

impl<'de> serde::Deserialize<'de> for RequestJson {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = RequestJson;
            fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.write_str("JSON with each object field supplied once")
            }
            fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
                Ok(RequestJson(Value::Null))
            }
            fn visit_bool<E: serde::de::Error>(self, value: bool) -> Result<Self::Value, E> {
                Ok(RequestJson(Value::Bool(value)))
            }
            fn visit_i64<E: serde::de::Error>(self, value: i64) -> Result<Self::Value, E> {
                Ok(RequestJson(value.into()))
            }
            fn visit_u64<E: serde::de::Error>(self, value: u64) -> Result<Self::Value, E> {
                Ok(RequestJson(value.into()))
            }
            fn visit_f64<E: serde::de::Error>(self, value: f64) -> Result<Self::Value, E> {
                serde_json::Number::from_f64(value)
                    .map(|number| RequestJson(Value::Number(number)))
                    .ok_or_else(|| E::custom("JSON numbers must be finite"))
            }
            fn visit_str<E: serde::de::Error>(self, value: &str) -> Result<Self::Value, E> {
                Ok(RequestJson(Value::String(value.into())))
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                mut sequence: A,
            ) -> Result<Self::Value, A::Error> {
                let mut values = Vec::new();
                while let Some(RequestJson(value)) = sequence.next_element()? {
                    values.push(value);
                }
                Ok(RequestJson(Value::Array(values)))
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut object: A,
            ) -> Result<Self::Value, A::Error> {
                let mut values = serde_json::Map::new();
                while let Some(key) = object.next_key::<String>()? {
                    if values.contains_key(&key) {
                        return Err(serde::de::Error::custom(format!("Field '{key}' was supplied more than once. Keep one intended value and resubmit")));
                    }
                    let RequestJson(value) = object.next_value()?;
                    values.insert(key, value);
                }
                Ok(RequestJson(Value::Object(values)))
            }
        }
        deserializer.deserialize_any(Visitor)
    }
}

pub fn value(bytes: &[u8]) -> Result<Value, serde_json::Error> {
    serde_json::from_slice::<RequestJson>(bytes).map(|RequestJson(value)| value)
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
