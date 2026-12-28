use super::{read_file, App, Client, Edit, Target};
use anyhow::{bail, ensure, Context, Result};
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::{json, Value};
use std::{collections::HashSet, fmt, path::PathBuf};

// Value alone silently collapses duplicate keys, including unrelated permissions.
struct Unique;
impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        d.deserialize_any(Unique)
    }
}
impl<'de> Visitor<'de> for Unique {
    type Value = Self;
    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("unambiguous JSON")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self, A::Error> {
        let mut keys = HashSet::new();
        while let Some(key) = map.next_key::<String>()? {
            if !keys.insert(key) {
                return Err(de::Error::custom("duplicate key"));
            }
            map.next_value::<Unique>()?;
        }
        Ok(self)
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self, A::Error> {
        while seq.next_element::<Unique>()?.is_some() {}
        Ok(self)
    }
    fn visit_str<E>(self, _: &str) -> Result<Self, E> {
        Ok(self)
    }
    fn visit_bool<E>(self, _: bool) -> Result<Self, E> {
        Ok(self)
    }
    fn visit_i64<E>(self, _: i64) -> Result<Self, E> {
        Ok(self)
    }
    fn visit_u64<E>(self, _: u64) -> Result<Self, E> {
        Ok(self)
    }
    fn visit_f64<E>(self, _: f64) -> Result<Self, E> {
        Ok(self)
    }
    fn visit_unit<E>(self) -> Result<Self, E> {
        Ok(self)
    }
}

fn related(s: &str) -> bool {
    let s = s.to_ascii_lowercase();
    s.contains("mimir") || s.contains("muninn")
}

fn command(client: Client, app: App) -> String {
    let root = match client {
        Client::Codex => r#"${CODEX_HOME:-$HOME/.codex}"#,
        Client::Claude => r#"${CLAUDE_CONFIG_DIR:-$HOME/.claude}"#,
    };
    format!("cat \"{root}/{}-reminder.md\"", app.name())
}

fn check_inline(target: &Target) -> Result<()> {
    let Some(bytes) = read_file(&target.root.join("config.toml"))? else {
        return Ok(());
    };
    let parsed: toml::Value = toml::from_str(std::str::from_utf8(&bytes)?)
        .map_err(|_| anyhow::anyhow!("Check Codex config.toml syntax"))?;
    ensure!(
        parsed
            .get("features")
            .and_then(|f| f.get("hooks"))
            .and_then(|v| v.as_bool())
            != Some(false),
        "Codex hooks are disabled"
    );
    if let Some(hooks) = parsed.get("hooks").and_then(|v| v.as_table()) {
        for (key, value) in hooks {
            if key.replace('_', "").eq_ignore_ascii_case("sessionstart")
                && related(&value.to_string())
            {
                bail!("Review the existing inline Codex reminder");
            }
        }
    }
    Ok(())
}

pub(super) struct Hooks {
    pub path: PathBuf,
    pub raw: Option<Vec<u8>>,
    doc: Value,
    location: Option<(usize, usize, App)>,
}

impl Hooks {
    pub fn load(target: &Target) -> Result<Self> {
        let name = match target.client {
            Client::Codex => {
                check_inline(target)?;
                "hooks.json"
            }
            Client::Claude => "settings.json",
        };
        let path = target.root.join(name);
        let raw = read_file(&path)?;
        let mut doc = match &raw {
            None => json!({}),
            Some(bytes) => {
                serde_json::from_slice::<Unique>(bytes)
                    .context("Invalid or duplicate JSON settings")?;
                serde_json::from_slice::<Value>(bytes)?
            }
        };
        ensure!(
            doc.is_object() && doc["disableAllHooks"] != true,
            "Invalid settings or hooks disabled"
        );
        let hooks = doc
            .as_object_mut()
            .unwrap()
            .entry("hooks")
            .or_insert_with(|| json!({}));
        let groups = hooks
            .as_object_mut()
            .context("Expected hooks object")?
            .entry("SessionStart")
            .or_insert_with(|| json!([]))
            .as_array()
            .context("Expected SessionStart array")?;
        let mut location = None;
        for (i, group) in groups.iter().enumerate() {
            let actions = group["hooks"]
                .as_array()
                .context("Expected SessionStart actions")?;
            for (j, hook) in actions.iter().enumerate() {
                ensure!(hook.is_object(), "Invalid SessionStart action");
                if !related(&hook.to_string()) {
                    continue;
                }
                ensure!(
                    location.is_none(),
                    "Multiple Mimir or Muninn reminders found"
                );
                let cmd = hook["command"]
                    .as_str()
                    .context("Review custom SessionStart hook")?;
                let owner = [App::Mimir, App::Muninn]
                    .into_iter()
                    .find(|app| {
                        cmd == command(target.client, *app)
                            || (target.client == Client::Claude
                                && target.root == target.home.join(".claude")
                                && cmd
                                    == format!("cat \"$HOME/.claude/{}-reminder.md\"", app.name()))
                    })
                    .context("Review custom SessionStart command")?;
                ensure!(
                    group.as_object().unwrap().keys().all(|k| k == "hooks")
                        && hook["type"] == "command"
                        && hook.as_object().unwrap().keys().all(|k| matches!(
                            k.as_str(),
                            "command" | "type" | "statusMessage" | "timeout"
                        )),
                    "Review conditional or customized SessionStart hook"
                );
                location = Some((i, j, owner));
            }
        }
        Ok(Self {
            path,
            raw,
            doc,
            location,
        })
    }

    pub fn current(&self) -> Option<App> {
        self.location.map(|(_, _, app)| app)
    }

    pub fn add(&mut self, client: Client, owner: App) {
        self.doc["hooks"]["SessionStart"]
            .as_array_mut()
            .unwrap()
            .push(json!({
                "hooks":[{"type":"command","command":command(client,owner),"timeout":5}]
            }));
    }

    pub fn remove(&mut self) {
        let (i, j, _) = self.location.unwrap();
        let groups = self.doc["hooks"]["SessionStart"].as_array_mut().unwrap();
        let actions = groups[i]["hooks"].as_array_mut().unwrap();
        actions.remove(j);
        if actions.is_empty() {
            groups.remove(i);
        }
        if groups.is_empty() {
            self.doc["hooks"]
                .as_object_mut()
                .unwrap()
                .remove("SessionStart");
        }
        if self.doc["hooks"].as_object().unwrap().is_empty() {
            self.doc.as_object_mut().unwrap().remove("hooks");
        }
    }

    pub fn edit(&self) -> Result<Edit> {
        let mut bytes = serde_json::to_vec_pretty(&self.doc)?;
        bytes.push(b'\n');
        Ok(Edit {
            path: self.path.clone(),
            before: self.raw.clone(),
            after: Some(bytes),
        })
    }
}
