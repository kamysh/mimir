//! Interactive judge client. Only a deliberate decision returns a Review.
use super::{
    super::{
        config::RuntimeConfig,
        mailbox::{Command, Discussion, Reply, Selection},
        state::RepairCase,
    },
    dialogue_text, dispatch,
    terminal::{self, cells, clean, wrap, Key, Terminal},
};
use anyhow::{ensure, Result};
use mimir_core::learning::{Candidate, ExperienceState, Review};
use serde_json::Value;
use std::{
    io::{self, Write},
    path::Path,
    time::{Duration, Instant},
};

type Blocks = Vec<(String, String)>;
const ASK: &str =
    "What should we remember from this incident? Explain the evidence and the limits.";
const CYAN: &str = "\x1b[1;36m";
const GREEN: &str = "\x1b[1;32m";
const GOLD: &str = "\x1b[1;33m";
const RESET: &str = "\x1b[0m";

fn detail(value: &Value) -> String {
    match value {
        Value::Object(map) => map
            .iter()
            .map(|(k, v)| format!("{}: {}", k.replace('_', " "), detail(v)))
            .collect::<Vec<_>>()
            .join(" · "),
        Value::Array(a) => a.iter().map(detail).collect::<Vec<_>>().join(", "),
        Value::String(s) => s.clone(),
        _ => value.to_string(),
    }
}

fn proposal(review: &Review, full: bool) -> Blocks {
    let mut items = vec![];
    for candidate in &review.candidates {
        match candidate {
            Candidate::Pattern {
                situation,
                approach,
                key,
            } => items.push((
                format!("Procedure · {key}"),
                format!("When  {situation}\nDo    {approach}"),
            )),
            Candidate::Belief {
                content,
                key,
                supporting_passage_id,
                memory_type,
            } => items.push((
                format!("Belief · {key}"),
                format!(
                    "{content}\n{memory_type:?} · supporting passage {}",
                    supporting_passage_id
                        .map(|v| v.to_string())
                        .unwrap_or_else(|| "missing".into())
                ),
            )),
        }
    }
    if items.is_empty() {
        items.push((
            "No new belief or procedure".into(),
            "Saving records the finding and completes this incident.".into(),
        ));
    }
    if let Ok(Value::Object(map)) = serde_json::to_value(review) {
        for (name, v) in map {
            if name == "candidates" {
                continue;
            }
            if let Some(arr) = v.as_array().filter(|a| !a.is_empty()) {
                let title = name.replace('_', " ");
                if full {
                    for item in arr {
                        items.push((title.clone(), detail(item)));
                    }
                } else {
                    items.push((
                        format!("{} · {}", title, arr.len()),
                        "See Proposal for details.".into(),
                    ));
                }
            }
        }
    }
    items
}

struct Screen {
    pages: [Blocks; 3],
    page: usize,
    scroll: usize,
    input: Vec<char>,
    cursor: usize,
    confirming: bool,
    status: String,
    revision: usize,
    active: Option<Review>,
    previous: Option<Review>,
    answerable: bool,
    history: Blocks,
    failed: bool,
    retrying: bool,
}

impl Screen {
    fn new(row: &ExperienceState, case: &RepairCase) -> Self {
        let e = &row.experience;
        let why = match &case.dialogue {
            Some(m) => dialogue_text(m),
            None => format!(
                "{}\n{}",
                case.explanation
                    .replace(" Supply or correct the review.", ""),
                case.detail
            ),
        };
        let mut chat = vec![
            ("Why the judge stopped".into(), why.clone()),
            ("What happened".into(), e.context.clone()),
            ("Action".into(), e.action.clone()),
        ];
        if let Some(text) = e.evidence.first() {
            chat.push(("Evidence · Tab for all sources".into(), text.clone()));
        }
        let mut evidence = vec![(
            format!("{} · revision {}", e.project, row.revision),
            format!(
                "{}\n{}\n{}\nOutcome · {:?}",
                e.id, e.context, e.action, e.outcome
            ),
        )];
        for (i, text) in e.evidence.iter().enumerate() {
            evidence.push((format!("Evidence {i}"), text.clone()));
        }
        for source in &e.source_records {
            evidence.push((source.source_ref.clone(), source.text.clone()));
        }
        for item in &e.learning_items {
            evidence.push((item.actor.clone(), item.statement.clone()));
        }
        Self {
            pages: [
                chat,
                evidence,
                vec![(
                    "No proposal yet".into(),
                    "Return to Dialogue to ask the judge.".into(),
                )],
            ],
            page: 0,
            scroll: 0,
            input: vec![],
            cursor: 0,
            confirming: false,
            status: String::new(),
            revision: 0,
            active: None,
            previous: None,
            answerable: false,
            history: vec![("Recorded blocker".into(), why)],
            failed: false,
            retrying: false,
        }
    }

    fn turn(&self, selection: &Selection) -> Command {
        let discussion = (!self.retrying).then(|| {
            let mut messages = self.history.clone();
            messages.push(("Operator".into(), self.message()));
            Box::new(Discussion {
                messages,
                previous: self.previous.clone(),
            })
        });
        Command::Prepare {
            selection: Box::new(selection.clone()),
            discussion,
            disconnect: None,
        }
    }

    fn message(&self) -> String {
        let text = self.input.iter().collect::<String>();
        if self.retrying {
            "Retry from original evidence".into()
        } else if text.trim().is_empty() {
            ASK.into()
        } else {
            text
        }
    }

    fn receive(&mut self, row: &ExperienceState, reply: Reply) -> Result<()> {
        let (answer, new) = match reply {
            Reply::Prepared(d) => {
                ensure!(
                    d.expected_review == row.review_revision
                        && d.review.experience_id == row.experience.id
                        && d.review.experience_revision == row.revision,
                    "Source changed. Reopen the case."
                );
                (d.review.rationale.clone(), Some(d.review))
            }
            Reply::Question(q) => (q, None),
            Reply::Report { report, .. } => {
                let reason = report
                    .failure_detail
                    .clone()
                    .or_else(|| report.diagnostic.as_ref().map(|d| d.detail.clone()))
                    .or_else(|| {
                        report
                            .deferred_reviews
                            .iter()
                            .find(|pin| pin.id == row.experience.id && pin.revision == row.revision)
                            .and_then(|pin| pin.repair.as_ref())
                            .map(super::case_summary)
                    })
                    .or(report.block_reason)
                    .unwrap_or_else(|| {
                        "No draft returned. Reopen the case to check its state.".into()
                    });
                anyhow::bail!("{reason}")
            }
            Reply::Repaired => anyhow::bail!("Already reviewed. Return to the list."),
            _ => anyhow::bail!("Unexpected watcher response. Reopen this case."),
        };
        let user = self.message();
        self.history.extend([
            ("Operator".into(), user.clone()),
            ("Judge".into(), answer.clone()),
        ]);
        self.pages[0].extend([("You".into(), user), ("Judge".into(), answer)]);
        self.status = if let Some(draft) = &new {
            self.revision += 1;
            let mut summary = proposal(draft, false);
            summary[0].0 = format!("Proposal {} · {}", self.revision, summary[0].0);
            self.pages[0].extend(summary);
            let mut current = vec![(
                format!("Proposal {} · {}", self.revision, row.experience.id),
                draft.rationale.clone(),
            )];
            current.extend(proposal(draft, true));
            if let Some(old) = &self.previous {
                current.push(("Previous proposal".into(), old.rationale.clone()));
                current.extend(proposal(old, true));
            }
            self.pages[2] = current;
            "F2 to decide · or continue talking".into()
        } else {
            self.pages[2] = vec![(
                "Question pending".into(),
                "Answer in Dialogue before deciding.".into(),
            )];
            "Reply to the judge in your own words".into()
        };
        if self.retrying && new.is_some() {
            self.confirming = true;
        }
        self.retrying = false;
        if new.is_some() {
            self.previous.clone_from(&new);
        }
        self.active = new;
        self.input.clear();
        self.cursor = 0;
        self.failed = false;
        self.page = if self.confirming { 2 } else { 0 };
        self.scroll = if self.confirming { 0 } else { usize::MAX };
        Ok(())
    }

    fn render(&mut self, term: &Terminal, waiting: Option<Instant>, prior: i64) -> io::Result<()> {
        let (w, h) = term.size();
        let mut out = io::stdout().lock();
        if w < 40 || h < 12 {
            write!(out, "\x1b[H\x1b[2JResize to 40x12 · Ctrl-Q exits")?;
            out.flush()?;
            return Ok(());
        }
        let width = (w - 4).min(98);
        let col = (w - width) / 2 + 1;
        let mut frame = String::from("\x1b[?25l\x1b[H");
        let mut line =
            |y: usize, t: &str| frame.push_str(&format!("\x1b[{y};1H\x1b[2K\x1b[{col}G{t}{RESET}"));
        line(
            1,
            &format!(
                "{CYAN}MIMIR  /  JUDGE{RESET}    {}",
                if self.confirming { "Confirm" } else { "Repair" }
            ),
        );
        let labels = ["Dialogue", "Evidence", "Proposal"];
        let tabs = labels
            .iter()
            .enumerate()
            .map(|(i, s)| {
                if i == self.page {
                    format!("\x1b[7m {s} {RESET}")
                } else {
                    format!(" {s} ")
                }
            })
            .collect::<Vec<_>>()
            .join("  ");
        line(2, &tabs);
        let mut rows = vec![];
        let mut confirm = vec![];
        let blocks = if self.confirming {
            let draft = self.active.as_ref().expect("preview");
            confirm.push((
                format!(
                    "Save proposal {} · revision {}",
                    self.revision, draft.experience_revision
                ),
                draft.rationale.clone(),
            ));
            if prior > 0 {
                confirm.push((
                    "Replaces earlier findings".into(),
                    "Prior learning effects will be recomputed.".into(),
                ));
            }
            confirm.extend(proposal(draft, true));
            &confirm
        } else {
            &self.pages[self.page]
        };
        for (title, body) in blocks {
            if !rows.is_empty() && h >= 22 {
                rows.push(String::new());
            }
            let color = if title.starts_with("Why") || title.starts_with("Could") {
                GOLD
            } else if title.starts_with("Proposal") || title == "Judge" {
                GREEN
            } else {
                CYAN
            };
            rows.extend(
                wrap(title, width)
                    .into_iter()
                    .map(|t| format!("{color}{t}")),
            );
            rows.extend(wrap(body, width));
        }
        let slots = h - 6;
        self.scroll = self.scroll.min(rows.len().saturating_sub(slots));
        let label = if rows.len() > slots {
            format!(
                " ↑↓ {}–{} / {} ",
                self.scroll + 1,
                self.scroll + slots,
                rows.len()
            )
        } else {
            String::new()
        };
        line(
            3,
            &format!(
                "\x1b[2m{}{}",
                "─".repeat(width.saturating_sub(label.chars().count())),
                label
            ),
        );
        for i in 0..slots {
            line(
                i + 4,
                rows.get(i + self.scroll).map(String::as_str).unwrap_or(""),
            );
        }
        let (status, hint) = if let Some(start) = waiting {
            (
                format!("Waiting for judge · {}s", start.elapsed().as_secs()),
                if self.retrying {
                    "Esc leave   Tab inspect   ^Q quit"
                } else {
                    "Esc cancel   Tab inspect   ^Q quit"
                },
            )
        } else if self.confirming {
            (
                "Reject leaves the incident pending".into(),
                "^S save    R reject    Esc back",
            )
        } else if self.failed && self.retrying {
            ("Retry failed".into(), "Enter retry   Esc back   ^Q quit")
        } else if self.failed {
            (
                "Your message is still here".into(),
                "Enter retry   Esc edit   ^Q quit",
            )
        } else {
            (
                if self.status.is_empty() {
                    "Enter asks the judge for a proposal".into()
                } else {
                    self.status.clone()
                },
                if self.answerable && self.page == 0 {
                    "^B save answer  Enter discuss  ^Q"
                } else if width >= 66 {
                    "Enter send   Tab views   ↑↓ scroll   F2 decide   Esc back   ^Q quit"
                } else {
                    "Enter send  Tab views  F2 act  ^Q"
                },
            )
        };
        line(h - 2, &format!("{GOLD}{}", wrap(&status, width)[0]));
        let mut cursor = 0;
        let mut start = self.cursor;
        while start > 0 && cursor + cells(self.input[start - 1]) <= width - 4 {
            start -= 1;
            cursor += cells(self.input[start]);
        }
        let mut space = width - 2;
        let visible = self.input[start..]
            .iter()
            .copied()
            .take_while(|ch| {
                let Some(rest) = space.checked_sub(cells(*ch)) else {
                    return false;
                };
                space = rest;
                true
            })
            .collect::<String>();
        let prompt = if self.confirming {
            "Save exactly these changes?"
        } else if self.retrying {
            "Retry from original evidence"
        } else if visible.is_empty() {
            "Ask a question or add context"
        } else {
            &visible
        };
        line(
            h - 1,
            &format!(
                "{CYAN}› {RESET}{}{}",
                if visible.is_empty() { "\x1b[2m" } else { "" },
                clean(prompt)
            ),
        );
        line(h, &format!("\x1b[2m{hint}"));
        if waiting.is_none() && !self.confirming && !self.failed {
            frame.push_str(&format!("\x1b[{};{}H\x1b[?25h", h - 1, col + 2 + cursor));
        }
        out.write_all(frame.as_bytes())?;
        out.flush()?;
        Ok(())
    }
}

pub(super) enum Decision {
    Answer(String),
    Submit(Box<Review>),
}

pub(super) async fn conversation(
    settings: &RuntimeConfig,
    directory: &Path,
    row: &ExperienceState,
    case: &RepairCase,
    selection: &Selection,
    phase: super::Phase,
    opening: super::Opening,
) -> Result<Option<Decision>> {
    let terminal = Terminal::enter()?;
    let mut ui = Screen::new(row, case);
    let mut buf = Vec::new();
    let mut request = None;
    let mut waiting = None;
    let mut dirty = true;
    let mut size = terminal.size();
    let mut second = 0;
    let mut idle = false;
    ui.answerable =
        super::lifecycle::admit(phase, super::Request::Answer) == super::Effect::RecordAnswer;
    if ui.answerable {
        ui.status = "Answer or question the judge".into();
    }
    if opening == super::Opening::Preview {
        ui.retrying = true;
        ui.history.clear();
        ui.pages[0] = vec![(
            if phase == super::Phase::Draft {
                "Prepare from saved evidence"
            } else {
                "Retry from original evidence"
            }
            .into(),
            if phase == super::Phase::Draft {
                "Your answer is saved. Preparing a draft for your approval."
            } else {
                "No answer is needed. Nothing is saved until you approve a draft."
            }
            .into(),
        )];
        request = Some(Box::pin(dispatch(settings, directory, ui.turn(selection))));
        waiting = Some(Instant::now());
    }
    loop {
        let now = waiting.map(|t| t.elapsed().as_secs()).unwrap_or(0);
        if dirty || now != second || size != terminal.size() {
            size = terminal.size();
            second = now;
            ui.render(&terminal, waiting, row.review_revision)?;
            dirty = false;
        }
        tokio::select! {
            result=async {request.as_mut().expect("active turn").await}, if request.is_some()=>{
                request=None;waiting=None;dirty=true;
                if let Err(error)=result.and_then(|reply|ui.receive(row,reply)){
                    ui.failed=true;
                    ui.pages[0].push(("Could not get a proposal".into(),format!("{error:#}")));
                    ui.scroll=usize::MAX;ui.page=0;
                }
                continue;
            }
            _=tokio::time::sleep(Duration::from_millis(35))=>{}
        }
        let len = buf.len();
        terminal.read(&mut buf)?;
        let quiet = idle && len == buf.len();
        idle = len == buf.len();
        while let Some(key) = terminal::key(&mut buf, quiet) {
            dirty = true;
            match key {
                Key::Quit => return Ok(None),
                _ if size.0 < 40 || size.1 < 12 => continue,
                Key::Scroll(n) => ui.scroll = ui.scroll.saturating_add_signed(n as isize),
                Key::Back if ui.retrying => return Ok(None),
                Key::Back if waiting.is_some() || ui.failed || ui.confirming => {
                    request = None;
                    waiting = None;
                    ui.confirming = false;
                    ui.failed = false;
                    ui.status = "No changes submitted".into();
                    ui.page = 0;
                    ui.scroll = usize::MAX;
                }
                Key::Save if ui.confirming => {
                    return Ok(ui.active.map(Box::new).map(Decision::Submit))
                }
                Key::Text(t) if ui.confirming && t.eq_ignore_ascii_case("r") => return Ok(None),
                _ if ui.confirming => continue,
                Key::Tab => {
                    ui.page = (ui.page + 1) % 3;
                    ui.scroll = if ui.page == 0 { usize::MAX } else { 0 };
                }
                _ if waiting.is_some() => continue,
                Key::Back if ui.page != 0 => {
                    ui.page = 0;
                    ui.scroll = usize::MAX;
                }
                Key::Back => return Ok(None),
                Key::Answer if ui.answerable && ui.page == 0 => {
                    let answer = ui.input.iter().collect::<String>();
                    if !answer.trim().is_empty() {
                        return Ok(Some(Decision::Answer(answer)));
                    }
                    ui.status = "Type an answer to the original question first".into();
                }
                Key::Enter => {
                    ui.page = 0;
                    ui.scroll = usize::MAX;
                    request = Some(Box::pin(dispatch(settings, directory, ui.turn(selection))));
                    waiting = Some(Instant::now());
                }
                _ if ui.failed => continue,
                Key::Decide if !ui.input.is_empty() => {
                    ui.status = "Send first or clear with Ctrl-U".into()
                }
                Key::Decide if ui.active.is_some() => {
                    ui.confirming = true;
                    ui.scroll = 0;
                    ui.page = 2;
                    break;
                }
                Key::Decide => ui.status = "Enter to ask for a proposal".into(),
                Key::Text(t) => {
                    ui.input.splice(ui.cursor..ui.cursor, t.chars());
                    ui.cursor += t.chars().count();
                    ui.page = 0;
                    ui.scroll = usize::MAX;
                    ui.status = "Enter discusses · Ctrl-U clears".into();
                }
                Key::Clear => {
                    ui.input.clear();
                    ui.cursor = 0;
                    ui.status.clear();
                }
                Key::Left => ui.cursor = ui.cursor.saturating_sub(1),
                Key::Right => ui.cursor = (ui.cursor + 1).min(ui.input.len()),
                Key::Home => ui.cursor = 0,
                Key::End => ui.cursor = ui.input.len(),
                Key::Delete if ui.cursor > 0 => {
                    ui.cursor -= 1;
                    ui.input.remove(ui.cursor);
                }
                _ => {}
            }
        }
    }
}
