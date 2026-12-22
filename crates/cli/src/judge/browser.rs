//! Read-only diagnosis until the operator explicitly opens the repair flow.
use super::{
    cases, config,
    lifecycle::{self, Phase},
    repair,
    repair::terminal::{self, Key, Terminal},
    state::RepairCase,
};
use anyhow::Result;
use serde_json::Value;
use std::{
    io::{self, Write},
    path::Path,
    time::Duration,
};
use tokio_postgres::Client;
use uuid::Uuid;

struct Case {
    id: Uuid,
    revision: i64,
    project: String,
    context: String,
    repair: RepairCase,
    phase: Phase,
    prior_review: i64,
}

async fn list(db: &Client, project: &Option<String>) -> Result<Vec<Case>> {
    // A case can be committed before the diagnostic transaction assigns its ID.
    // Never fall back to another experience or another revision.
    let rows=db.query(
        "SELECT c.experience_id,c.source_revision,e.project,v.payload->>'context',c.remedy,e.reviewed_revision,
                e.review_revision
         FROM mimir_review_repair_cases c
         JOIN mimir_experiences e ON e.id=c.experience_id AND COALESCE(e.queued_revision,e.revision)=c.source_revision
         JOIN mimir_experience_versions v ON v.experience_id=e.id AND v.revision=c.source_revision
         LEFT JOIN LATERAL (
            SELECT created_at FROM mimir_failed_review_transcripts
            WHERE experience_id=c.experience_id AND source_revision=c.source_revision
            ORDER BY created_at DESC,id DESC LIMIT 1
         ) t ON true
         WHERE ($1::text IS NULL OR e.project=$1)
           AND (e.reviewed_revision<COALESCE(e.queued_revision,e.revision) OR c.remedy->>'remedy'='answer_question')
         ORDER BY t.created_at DESC NULLS LAST,c.experience_id",
        &[project],
    )
    .await?
    ;
    let mut visible = Vec::new();
    for r in rows {
        let id = r.try_get(0)?;
        let revision = r.try_get(1)?;
        let repair: RepairCase = serde_json::from_value(r.try_get(4)?)?;
        let held = super::state::DeferredReview {
            id,
            revision,
            repair: Some(repair.clone()),
        };
        let reviewed: i64 = r.try_get(5)?;
        let phase = lifecycle::observe(db, &held, revision, reviewed).await?;
        if lifecycle::visible(phase) {
            visible.push(Case {
                phase,
                id,
                revision,
                project: r.try_get(2)?,
                context: r.try_get(3)?,
                repair,
                prior_review: r.try_get(6)?,
            });
        }
    }
    Ok(visible)
}

pub(super) fn protocol_failure(events: &[Value]) -> Option<String> {
    let last = events.last()?;
    if last["kind"] != "host_handoff" && last["kind"] != "missing_submission" {
        return None;
    }
    let mut message = String::new();
    if let Some(rejected) = events.iter().rev().find(|e| {
        matches!(
            e["kind"].as_str(),
            Some("tool_rejection" | "tool_parse_rejection" | "message_rejection")
        )
    }) {
        let detail = &rejected["detail"];
        let reason = detail
            .as_str()
            .or_else(|| detail["reason"].as_str())
            .unwrap_or("See the attempt history for the rejected input.");
        message.push_str(&format!("Mimir rejected the judge’s request. {reason}"));
    } else if last["kind"] == "host_handoff" {
        message.push_str("The judge asked Mimir to save a review but supplied no review to save. You do not need to answer this request.");
    } else {
        message.push_str(
            "The judge stopped before returning its assessment. There is no draft to approve.",
        );
    }
    message.push_str(" If this case is still open, select it in judge diagnose to inspect the evidence and prepare a new draft.");
    Some(message)
}

impl Case {
    fn retry_handoff(&self) -> bool {
        matches!(self.phase, Phase::Retry | Phase::Release)
    }

    fn category(&self) -> &'static str {
        match self.phase {
            Phase::Retry | Phase::Release => "Handoff",
            Phase::Draft => "Draft",
            Phase::Question | Phase::Followup => "Question",
            Phase::Backend => "Model",
            Phase::Client => "MCP",
            Phase::Access => "Database",
            Phase::Edit => "Review",
            _ => "Inspect",
        }
    }

    async fn pages(&self, db: &Client) -> Result<[String; 2]> {
        let mut history = String::new();
        let mut why = self.repair.explanation.clone();
        let mut detail = self.repair.detail.clone();
        let attempts = db
            .query(
                "SELECT transcript,id FROM mimir_failed_review_transcripts
            WHERE experience_id=$1 AND source_revision=$2 ORDER BY created_at DESC,id DESC",
                &[&self.id, &self.revision],
            )
            .await?;
        for row in attempts {
            let id: Uuid = row.try_get(1)?;
            history.push_str(&format!("Attempt {id}\n"));
            let transcript: Value = row.try_get(0)?;
            if let Some(events) = transcript["events"].as_array() {
                for (i, event) in events.iter().enumerate() {
                    let kind = event["kind"].as_str().unwrap_or("event").replace('_', " ");
                    let tool = event["tool"].as_str().unwrap_or("");
                    let data = &event["detail"];
                    let text = if let Some(s) = data.as_str().or_else(|| data["reasoning"].as_str())
                    {
                        s.to_owned()
                    } else {
                        serde_json::to_string_pretty(data)?
                    };
                    history.push_str(&format!("{}. {kind} {tool}\n{text}\n\n", i + 1));
                }
            }
        }
        if history.is_empty() {
            history = "No transcript is available for this source revision.".into()
        }
        if self.phase == Phase::Draft {
            return Ok([format!(
                "Your answer is saved. Press Enter to prepare a draft. Saving the review requires approval.\n\nExperience\n{}\n{} · revision {}",
                self.context, self.id, self.revision
            ), history]);
        }
        if self.retry_handoff() {
            return Ok([format!(
                "The judge did not return a review Mimir could save. No answer is needed.\n\nPress Enter to retry from the original evidence. You can inspect the draft before saving.\n\nExperience\n{}\n{} · revision {}",
                self.context, self.id, self.revision
            ), history]);
        }
        if self.phase == Phase::InspectOnly {
            return Ok([format!("The question record is incomplete. Inspect the source before supplying a corrected review.\n\n{}\n{} · revision {}", self.context, self.id, self.revision), history]);
        }
        if let Some(msg) = &self.repair.dialogue {
            detail = repair::dialogue_text(msg);
        }
        if !detail.is_empty() && detail != why {
            why.push_str(&format!("\n\n{detail}"));
        }
        let (_, next) = super::diagnose::action_for_case(&self.repair);
        Ok([
            format!(
                "{why}\n\nNext step\n{next}\n\nExperience\n{}\n{} · revision {}",
                self.context, self.id, self.revision
            ),
            history,
        ])
    }
}

fn line(text: &str, width: usize) -> String {
    let mut used = 0;
    terminal::clean(text)
        .replace('\n', " ")
        .chars()
        .take_while(|c| {
            used += terminal::cells(*c);
            used <= width
        })
        .collect()
}

pub(super) async fn run(config_path: Option<&Path>, state_path: Option<&Path>) -> Result<bool> {
    let settings = config::load(config_path)?;
    let db = cases::connect(&settings.core.database).await?;
    let project = &settings.judge.project;
    let mut rows = list(&db, project).await?;
    if rows.is_empty() {
        return Ok(false);
    }
    let mut term = Terminal::enter()?;
    let mut selected = 0usize;
    let mut page = 0usize;
    let mut scroll = 0usize;
    let mut pages: Option<[String; 2]> = None;
    let mut status: String = super::state::resolve(state_path)
        .ok()
        .and_then(|dir| super::state::read(&dir).ok().flatten())
        .filter(|r| r.block_reason.as_deref() == Some("invalid_judge_reply"))
        .map(|_| "Invalid model reply discarded. No answer needed for that error.".into())
        .unwrap_or_default();
    let mut buf = vec![];
    let mut idle = false;
    let mut dirty = true;
    let mut stale = false;
    let mut size = term.size();
    loop {
        if dirty || size != term.size() {
            size = term.size();
            let (w, h) = size;
            let width = w.saturating_sub(2).max(1);
            let height = h.saturating_sub(5).max(1);
            let mut frame = String::from("\x1b[H\x1b[2J");
            let mut draw = |y: usize, style: &str, text: &str| {
                if y <= h {
                    frame.push_str(&format!(
                        "\x1b[{y};2H\x1b[{style}m{}\x1b[0m",
                        line(text, width)
                    ));
                }
            };
            if let Some(content) = &pages {
                let lines = terminal::wrap(&content[page], width);
                scroll = scroll.min(lines.len().saturating_sub(height));
                let title = if page == 0 {
                    "Why this failed"
                } else {
                    "Attempt history"
                };
                draw(
                    1,
                    "1;36",
                    &format!(
                        "{title} · {} · {} / {}",
                        rows[selected].project,
                        scroll + 1,
                        lines.len()
                    ),
                );
                for (i, l) in lines.iter().skip(scroll).take(height).enumerate() {
                    draw(i + 3, "0", l);
                }
                draw(
                    h,
                    "1;36",
                    if rows[selected].retry_handoff() {
                        "Enter Retry from original evidence   Tab History   Esc List   q Quit"
                    } else {
                        "Enter Repair   Tab Cause / history   ↑↓ Scroll   Esc List   q Quit"
                    },
                );
            } else {
                draw(
                    1,
                    "1;36",
                    &format!(
                        "Mimir judge · {} held reviews · {} / {}",
                        rows.len(),
                        selected + 1,
                        rows.len()
                    ),
                );
                draw(2, "2", "Project           Issue       Experience");
                let offset = selected
                    .saturating_sub(height / 2)
                    .min(rows.len().saturating_sub(height));
                for (i, c) in rows.iter().enumerate().skip(offset).take(height) {
                    let title = format!(
                        "{:<17} {:<11} {}",
                        line(&c.project, 16),
                        c.category(),
                        c.context
                    );
                    draw(
                        i - offset + 3,
                        if i == selected { "1;7" } else { "0" },
                        &title,
                    );
                }
                draw(
                    h,
                    "1;36",
                    "Enter Inspect   ↑↓ Move   PgUp/PgDn Page   r Refresh   q Quit",
                );
            }
            draw(h.saturating_sub(1), "33", &status);
            let mut out = io::stdout().lock();
            out.write_all(frame.as_bytes())?;
            out.flush()?;
            dirty = false;
        }
        tokio::time::sleep(Duration::from_millis(35)).await;
        let len = buf.len();
        term.read(&mut buf)?;
        let quiet = idle && len == buf.len();
        idle = len == buf.len();
        let Some(key) = terminal::key(&mut buf, quiet) else {
            continue;
        };
        dirty = true;
        if !stale {
            status.clear();
        }
        let detail = pages.is_some();
        let cursor = if detail { &mut scroll } else { &mut selected };
        let max = if detail { usize::MAX } else { rows.len() - 1 };
        match key {
            Key::Quit => break,
            Key::Text(t) if t == "q" => break,
            Key::Back if detail => {
                pages = None;
                scroll = 0;
                page = 0;
            }
            Key::Back => break,
            Key::Scroll(n) => *cursor = cursor.saturating_add_signed(n as isize).min(max),
            Key::Home => *cursor = 0,
            Key::End => *cursor = max,
            Key::Tab if detail => {
                page = 1 - page;
                scroll = 0;
            }
            Key::Enter if stale => continue,
            Key::Enter if !detail => match rows[selected].pages(&db).await {
                Ok(v) => pages = Some(v),
                Err(e) => status = format!("Cannot load attempt · {e:#}"),
            },
            Key::Text(t) if (detail && !stale) || t != "r" => continue,
            Key::Enter | Key::Text(_) => {
                let current = &rows[selected];
                let id = current.id;
                let revision = current.revision;
                if detail && !stale {
                    drop(term);
                    buf.clear();
                    let result = repair::run(
                        config_path,
                        state_path,
                        id,
                        current.revision,
                        current.retry_handoff(),
                        Some((&current.project, current.prior_review, &current.repair)),
                        None,
                    )
                    .await;
                    term = Terminal::enter()?;
                    status = match result {
                        Ok(0) => "Completed. List refreshed.".into(),
                        Ok(_) => "Review left pending.".into(),
                        Err(e) => format!("Cannot open repair · {e:#}"),
                    };
                }
                match list(&db, project).await {
                    Ok(updated) => {
                        stale = false;
                        pages = None;
                        scroll = 0;
                        page = 0;
                        if updated.is_empty() {
                            drop(term);
                            println!("No held reviews remain.");
                            return Ok(true);
                        }
                        rows = updated;
                        selected = rows
                            .iter()
                            .position(|c| c.id == id && c.revision == revision)
                            .unwrap_or(selected.min(rows.len() - 1));
                    }
                    Err(e) => {
                        stale = true;
                        status = format!("Refresh failed. Press r to retry. Actions paused. {e:#}");
                    }
                }
            }
            _ => {}
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::super::state::Remedy;
    use super::*;
    use serde_json::json;

    #[test]
    fn saved_question_and_released_handoff_have_distinct_owners() {
        let mut case = RepairCase::new(Remedy::AnswerQuestion, "Question", String::new());
        let id = Uuid::new_v4();
        case.question_id = Some(id);
        assert!(!case.awaiting_draft());
        assert!(!case.released_handoff());
        case.answers
            .push(json!({"question_id":id,"answer":"Use the observation"}));
        assert!(case.awaiting_draft());
        assert!(!case.released_handoff());
        case.question_id = None;
        assert!(!case.awaiting_draft());
        assert!(case.released_handoff());
    }

    #[test]
    fn only_current_missing_findings_are_retried() {
        let mut case = RepairCase::new(
            Remedy::EditReview,
            "Earlier attempt delegated a call",
            String::new(),
        );
        assert!(!case.fresh_retry());
        case.missing_finding = true;
        assert!(case.fresh_retry());
        for remedy in [
            Remedy::AnswerQuestion,
            Remedy::RestoreRead,
            Remedy::ChooseBackend,
            Remedy::RestoreClient,
        ] {
            case.remedy = remedy;
            assert!(!case.fresh_retry());
        }
    }

    #[test]
    fn distinguishes_missing_call_from_rejection() {
        let mut events = vec![json!({"kind":"explanation"}); 26];
        events.push(
            json!({"kind":"host_handoff","detail":{"reason":"No execution result received"}}),
        );
        events.push(json!({"kind":"host_handoff"}));
        let cause = protocol_failure(&events).unwrap();
        assert!(cause.contains("supplied no review"));
        assert!(cause.contains("judge diagnose"));
        events.insert(0, json!({"kind":"tool_request","tool":"review_experience"}));
        events.insert(
            1,
            json!({"kind":"tool_rejection","tool":"review_experience","detail":"revision changed"}),
        );
        let cause = protocol_failure(&events).unwrap();
        assert!(cause.contains("revision changed"));
        assert!(!cause.contains("supplied no review"));
        events.push(json!({"kind":"question"}));
        assert_eq!(protocol_failure(&events), None);
    }
}
