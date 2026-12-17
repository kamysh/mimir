use super::{
    config,
    mcp::Client,
    notification, runner,
    state::{self, DeferredReview, Remedy},
};
use anyhow::{anyhow, bail, ensure, Context, Result};
use mimir_core::{
    assessment::{Assessment, LearningItem},
    learning::{BeliefTarget, Candidate, ExperienceState, Review},
    learning_sources::CoverageStatus,
    validation::{Code, Fault, Segment},
};
use serde_json::{json, Value};
use std::io::{self, IsTerminal, Write};
pub(super) mod terminal;
mod tui;
use std::path::Path;
use uuid::Uuid;

pub(super) async fn run(
    config_path: Option<&Path>,
    state_path: Option<&Path>,
    id: Uuid,
    revision: i64,
    retry: bool,
    selected: Option<(&str, i64, &state::RepairCase)>,
    review: Option<&Path>,
) -> Result<i32> {
    ensure!(
        revision > 0,
        "Use the positive source revision shown in the alert."
    );
    let mut settings = config::load(config_path)?;
    let directory = state::resolve(state_path)?;
    let inspection = dispatch(
        &settings,
        &directory,
        super::mailbox::Command::InspectRepair { id, revision },
    )
    .await?;
    let super::mailbox::Reply::Inspection { current, held } = inspection else {
        bail!("The judge watcher returned an unexpected inspection reply.");
    };
    let mut held = held.map(|held| *held);
    if let Some((project, prior, expected)) = selected {
        ensure!(
            current
                .as_deref()
                .is_some_and(|row| row.experience.project == project
                    && row.review_revision == prior
                    && row.revision == revision)
                && held.as_ref().and_then(|pin| pin.repair.as_ref()) == Some(expected),
            "This case changed. Reopen it before choosing an action."
        );
    }
    let inspected_review = current
        .as_deref()
        .map(|row| (row.experience.project.clone(), row.review_revision));
    if retry
        && !held
            .as_ref()
            .and_then(|h| h.repair.as_ref())
            .is_some_and(state::RepairCase::fresh_retry)
    {
        println!("This case needs inspection, an answer or a service check. Open it with judge diagnose. No review was saved.");
        return Ok(super::INCOMPLETE);
    }
    let retry = retry
        || held
            .as_ref()
            .and_then(|h| h.repair.as_ref())
            .is_some_and(|case| case.remedy == Remedy::AnswerQuestion && case.fresh_retry());
    let scripted = review.is_some();
    let inspected = held.as_ref().and_then(|h| h.repair.clone());
    if let Some(case) = inspected.as_ref() {
        if !scripted
            && io::stdin().is_terminal()
            && io::stdout().is_terminal()
            && (retry || matches!(case.remedy, Remedy::EditReview | Remedy::AnswerQuestion))
        {
            if let Some(row) = current
                .as_deref()
                .filter(|r| r.revision == revision && r.reviewed_revision < revision)
            {
                let selection = selection(row, held.as_ref().expect("inspected case"));
                let decision = if !retry && case.remedy == Remedy::EditReview {
                    historical_edit(&settings, row, &selection.held).await?
                } else {
                    Historical::Absent
                };
                let Some(proposal) = (match decision {
                    Historical::Absent => {
                        tui::conversation(&settings, &directory, row, case, &selection, retry)
                            .await?
                    }
                    Historical::Cancelled => None,
                    Historical::Approved(draft) => Some(tui::Decision::Submit(draft)),
                }) else {
                    println!("The incident remains pending. No learning changes were submitted.");
                    return Ok(super::INCOMPLETE);
                };
                let proposal = match proposal {
                    tui::Decision::Answer(answer) => {
                        let receipt = dispatch(
                            &settings,
                            &directory,
                            super::mailbox::Command::Answer {
                                held: held.as_ref().expect("inspected question").clone(),
                                answer,
                            },
                        )
                        .await?;
                        ensure!(
                            matches!(receipt, super::mailbox::Reply::Answered(_)),
                            "Answer unconfirmed. Reopen the question to check."
                        );
                        println!("Answer saved. The judge will use it to prepare the review.");
                        return Ok(0);
                    }
                    tui::Decision::Submit(review) => *review,
                };
                println!("Saving the selected proposal and checking PostgreSQL…");
                let receipt = dispatch(&settings, &directory, replacement(selection, proposal)).await
                    .context("Save could not be confirmed. Reopen the case to check its state before retrying")?;
                ensure!(
                    matches!(receipt, super::mailbox::Reply::Report { code: 0, .. }),
                    "Unexpected save response. Reopen the case to check its state."
                );
                println!("Saved the selected proposal for {id}, revision {revision}.");
                return Ok(0);
            }
        }
        if !scripted {
            println!("Review case for experience {id}, source revision {revision}.");
            println!("{}", case_summary(case));
        }
        if !retry && review.is_none() && case.remedy == Remedy::AnswerQuestion {
            if case.dialogue.is_some() {
                ensure!(
                    case.user_question(),
                    "This case has an invalid question. No answer was saved."
                );
                let Some(answer) = prompt("Your answer (empty leaves the question open) > ")?
                    .filter(|text| !text.trim().is_empty())
                else {
                    println!("No answer saved. The question remains open.");
                    return Ok(super::INCOMPLETE);
                };
                let response = dispatch(
                    &settings,
                    &directory,
                    super::mailbox::Command::Answer {
                        held: held.as_ref().expect("held question").clone(),
                        answer,
                    },
                )
                .await?;
                let super::mailbox::Reply::Answered(saved) = response else {
                    bail!("The watcher did not confirm this answer. Reopen the case.");
                };
                held = Some(*saved);
                println!("Your answer is saved. The judge will use it to prepare the review.");
            } else if !case.answers.is_empty() {
                println!(
                    "The judge will prepare a review using the saved {}.",
                    if case.answers.len() == 1 {
                        "answer"
                    } else {
                        "answers"
                    }
                );
            }
        }
        if !retry
            && review.is_none()
            && !matches!(case.remedy, Remedy::EditReview | Remedy::AnswerQuestion)
        {
            // Check for a racing save before offering a configuration or account change.
            let Some(row) = current.as_ref() else {
                println!("This experience has been removed.");
                return Ok(0);
            };
            if row.revision != revision || row.reviewed_revision == revision {
                println!("Current source revision {}, last reviewed revision {}. This case needs no further action.",
                    row.revision, row.reviewed_revision);
                return Ok(0);
            }
            match case.remedy {
                Remedy::ChooseBackend => println!("The configured judge uses model {}. Edit [llm] to select another available backend/model or change its credentials. If you restored the existing account, choose verify.", settings.llm.model),
                Remedy::RestoreClient => println!("The configured review tool is {}. Edit [judge].mcp_command or restore that program, then verify it.", settings.judge.mcp_command),
                Remedy::RestoreRead => println!("Restore the review tool's database access, then verify that it can read this source."),
                Remedy::EditReview => unreachable!(),
                Remedy::AnswerQuestion => unreachable!(),
            }
            match prompt("[e]dit settings, [v]erify the corrected service, [q]uit > ")?.as_deref() {
                Some("e" | "edit") => {
                    let editor = std::env::var_os("EDITOR").unwrap_or_else(|| "vi".into());
                    ensure!(
                        tokio::process::Command::new(editor)
                            .arg(&settings.path)
                            .kill_on_drop(true)
                            .status()
                            .await?
                            .success(),
                        "The editor exited without confirming the change."
                    );
                    let updated = config::load(Some(&settings.path))?;
                    ensure!(
                        updated.core.database.host == settings.core.database.host
                            && updated.core.database.port == settings.core.database.port
                            && updated.core.database.dbname == settings.core.database.dbname,
                        "Reopen this repair using its original database."
                    );
                    settings = updated;
                }
                Some("v" | "verify") => {}
                _ => return Ok(super::INCOMPLETE),
            }
        }
    }
    let mut client = Client::start(
        &settings.judge.mcp_command,
        &settings.judge.mcp_args,
        &settings.path,
    )
    .await?;
    let value = client.tool("get_experience", json!({"id":id})).await?;
    ensure!(!value.is_null(), "The experience is unavailable. Check the configuration and the experience UUID in the alert.");
    let current: ExperienceState = serde_json::from_value(value)?;
    ensure!(
        current.experience.id == id && settings.judge.project.as_ref()
            .is_none_or(|project| *project == current.experience.project),
        "The experience is outside this judge's scope. Select the configuration that owns the review."
    );
    ensure!(
        current.revision == revision,
        "Source revision {revision} is no longer current. The current revision is {}. Review that source before applying a correction.",
        current.revision
    );

    if current.reviewed_revision == revision && current.review_revision > 0 {
        let key = DeferredReview {
            id,
            revision,
            repair: None,
        };
        announce_confirmed(&settings, &directory, &key, !scripted);
        return Ok(0);
    }
    let held = held.ok_or_else(|| anyhow!(
        "No deferred review for this revision. The watcher can select it normally. Use `mimir judge status` to inspect the latest attempt."
    ))?;
    ensure!(
        inspected_review == Some((current.experience.project.clone(), current.review_revision)),
        "The review changed. Reopen this case."
    );
    let selection = selection(&current, &held);
    let command = notification::repair_command(&settings, &directory, &held);
    if let Some(path) = review {
        let source = tokio::fs::read(path)
            .await
            .with_context(|| format!("Cannot read the corrected review at {}", path.display()))?;
        let corrected: Review = serde_json::from_slice(&source).with_context(|| {
            format!(
                "{} does not contain a valid review_experience JSON object",
                path.display()
            )
        })?;
        ensure!(
            corrected.experience_id == id && corrected.experience_revision == revision,
            "The corrected review must name the experience UUID and source revision from this repair case."
        );
        dispatch(&settings, &directory, replacement(selection, corrected)).await?;
        announce_confirmed(&settings, &directory, &held, false);
        return Ok(0);
    }

    client.stop().await;
    println!("Preparing a review from the recorded evidence for source revision {revision}.");
    let response = dispatch(
        &settings,
        &directory,
        super::mailbox::Command::Prepare {
            selection: selection.clone(),
            discussion: None,
            disconnect: None,
        },
    )
    .await;
    let response = match response {
        Ok(response) => response,
        Err(error) => {
            println!("The judge could not prepare a review. The case is still pending. {error:#}");
            return Ok(super::INCOMPLETE);
        }
    };
    let report = match response {
        super::mailbox::Reply::Prepared(draft) => {
            ensure!(
                draft.review.experience_id == id
                    && draft.review.experience_revision == revision
                    && draft.expected_review == current.review_revision,
                "The revision changed during preparation. Reopen the repair. No review was saved."
            );
            show_prepared(&current, &draft.review)?;
            if !matches!(
                prompt("[a] approve this review, [Enter] leave pending > ")?.as_deref(),
                Some("a" | "approve")
            ) {
                println!("The case is still pending. No review was saved.");
                return Ok(super::INCOMPLETE);
            }
            dispatch(&settings, &directory, replacement(selection, draft.review)).await?;
            announce_confirmed(&settings, &directory, &held, true);
            return Ok(0);
        }
        super::mailbox::Reply::Repaired => {
            println!("A review has already been saved for source revision {revision}.");
            return Ok(0);
        }
        super::mailbox::Reply::Report { report, .. } => report,
        _ => bail!("The judge did not report the preparation outcome."),
    };
    if report.corrected > 0 {
        bail!("The source changed during preparation. Open the current revision. No review was saved.");
    }
    println!("The judge did not prepare a review. The case is still pending.");
    let current_case = report
        .deferred_reviews
        .iter()
        .find(|case| case.id == id && case.revision == revision)
        .and_then(|case| case.repair.as_ref());
    if let Some(case) = current_case {
        println!("{}", case_summary(case));
    } else if let Some(diagnostic) = &report.diagnostic {
        println!("Why preparation stopped: {}", diagnostic.detail);
    } else if let Some(detail) = &report.failure_detail {
        println!("Why preparation stopped: {detail}");
    } else if let Some(reason) = &report.block_reason {
        println!("The watcher reported {reason}.");
    }
    if let Some(attempt) = report.diagnostics_id {
        println!(
            "Inspect this attempt: {}",
            notification::diagnostic_command(&settings.path, &directory, attempt)
        );
    }
    if current_case.is_some_and(|case| case.dialogue.is_some()) {
        println!("Answer the question with {command}");
    }
    Ok(super::INCOMPLETE)
}

fn show_prepared(current: &ExperienceState, review: &Review) -> Result<()> {
    println!(
        "\nProposed review for source revision {}",
        review.experience_revision
    );
    println!("{}", preview_text(&review.rationale));
    println!("\nRecorded evidence for this revision");
    for (index, evidence) in current.experience.evidence.iter().enumerate() {
        println!("[{index}] {}", preview_text(evidence));
        if let Some(source) = current.experience.source_records.get(index) {
            println!("    {}", preview_text(&source.text));
        }
    }
    println!("\nApproval applies to this incident and source revision. Enter leaves it pending and saves nothing further.");
    if current.review_revision > 0 {
        println!("Approval replaces the prior review and recomputes its learning effects.");
    }
    let serialized = serde_json::to_value(review)?;
    let changes: serde_json::Map<String, Value> = serialized
        .as_object()
        .expect("review object")
        .iter()
        .filter(|(_, value)| value.as_array().is_some_and(|entries| !entries.is_empty()))
        .map(|(field, value)| (field.clone(), value.clone()))
        .collect();
    if changes.is_empty() {
        println!("This draft proposes no new beliefs or patterns.");
    } else {
        println!("Approval also saves the review details below, including any proposed learning changes.");
        println!("{}", serde_json::to_string_pretty(&changes)?);
    }
    Ok(())
}

fn preview_text(value: &str) -> String {
    let mut rendered = String::with_capacity(value.len());
    for ch in value.chars() {
        if ch.is_control() && !matches!(ch, '\n' | '\t') {
            rendered.extend(ch.escape_default());
        } else {
            rendered.push(ch);
        }
    }
    rendered
}

fn selection(current: &ExperienceState, held: &DeferredReview) -> Box<super::mailbox::Selection> {
    Box::new(super::mailbox::Selection {
        held: held.clone(),
        project: current.experience.project.clone(),
        prior_review: current.review_revision,
    })
}

fn replacement(
    selection: Box<super::mailbox::Selection>,
    review: Review,
) -> super::mailbox::Command {
    super::mailbox::Command::Replace {
        selection,
        review: Box::new(review),
    }
}

async fn dispatch(
    settings: &config::RuntimeConfig,
    directory: &Path,
    command: super::mailbox::Command,
) -> Result<super::mailbox::Reply> {
    use super::mailbox::{self, Reply};
    let scope = mailbox::Scope::new(settings, directory);
    let mut stream = mailbox::connect(settings).await?;
    match mailbox::call(&mut stream, &scope, &command).await? {
        Reply::Refused(reason) => bail!("{reason}"),
        reply => Ok(reply),
    }
}

pub(super) async fn submit(
    client: &mut Client,
    current: &ExperienceState,
    mut review: Review,
) -> Result<()> {
    review.reviewer = "mimir-operator".into();
    review
        .validate()
        .context("The edited review is still invalid and has not been saved")?;
    let result = client
        .tool(
            "review_experience",
            json!({
                "review":review, "expected_review_revision":current.review_revision
            }),
        )
        .await;
    let submitted = result.as_ref().is_ok_and(|receipt| {
        receipt["experience"]["id"] == json!(current.experience.id)
            && receipt["revision"] == current.revision
            && receipt["reviewed_revision"] == current.revision
            && receipt["review_revision"]
                .as_i64()
                .is_some_and(|revision| revision > current.review_revision)
    });
    match runner::observe(client, current).await {
        Ok("confirmed") if submitted => Ok(()),
        Ok("confirmed") => bail!("A review is already saved for this revision. Inspect the saved review before applying your edits again."),
        Ok("corrected") => bail!("The source changed during repair. Open the current source revision before applying a correction."),
        Ok("pending") => match result {
            Ok(value) => bail!("The review is still pending. {}", value["reason"].as_str().unwrap_or("Mimir did not confirm a save.")),
            Err(error) => bail!("The review is still pending. {error}"),
        },
        _ => bail!("PostgreSQL has not confirmed the repair. Reopen the repair command to read the stored outcome before resubmitting."),
    }
}

fn prompt(label: &str) -> Result<Option<String>> {
    print!("{label}");
    io::stdout().flush()?;
    let mut answer = String::new();
    Ok((io::stdin().read_line(&mut answer)? != 0).then(|| answer.trim().to_owned()))
}

fn case_summary(case: &state::RepairCase) -> String {
    use super::interaction::Message;
    let (owner, next) = super::diagnose::action_for_case(case);
    let detail = match &case.dialogue {
        Some(Message::Question {
            question, context, ..
        }) => {
            format!("Question for {owner}: {question}\nContext: {context}")
        }
        Some(Message::Obstacle {
            reason,
            requested_remedy,
            ..
        }) => {
            format!(
                "Why the judge stopped: {reason}\nRequested action ({owner}): {requested_remedy}"
            )
        }
        _ if case.explanation == "The judge finished a fresh attempt without submitting a review. Supply or correct the review." => {
            "The judge reached the end of a fresh attempt without submitting a review. There is no draft to correct from that attempt.".into()
        }
        _ if !case.detail.is_empty() && case.detail != case.explanation => {
            format!("{}\n{}", case.explanation, case.detail)
        }
        _ => case.explanation.clone(),
    };
    format!("{detail}\nNext action ({owner}): {next}")
}

enum Historical {
    Absent,
    Cancelled,
    Approved(Box<Review>),
}

async fn historical_edit(
    settings: &config::RuntimeConfig,
    row: &ExperienceState,
    held: &DeferredReview,
) -> Result<Historical> {
    let db = mimir_core::db::connect(&settings.core.database).await?;
    let Some(trace) = super::cases::latest_attempt(&db, held).await? else {
        return Ok(Historical::Absent);
    };
    let Some(request) = trace["events"].as_array().and_then(|events| {
        events
            .iter()
            .rev()
            .find(|e| e["kind"] == "tool_request" && e["tool"] == "review_experience")
    }) else {
        return Ok(Historical::Absent);
    };
    let Ok(mut review) = serde_json::from_value::<Review>(request["detail"]["review"].clone())
    else {
        return Ok(Historical::Absent);
    };
    if review.experience_id != held.id
        || review.experience_revision != held.revision
        || review.assessments.is_empty()
    {
        return Ok(Historical::Absent);
    }
    let project = row.experience.project.as_str();
    let store = mimir_core::store::AgeStore::new(db, settings.core.database.dbname.clone())?;
    let mut visible = store.list_beliefs_by_project(project).await?;
    visible.sort_by_key(|b| (b.content.clone(), b.id));
    let choices: Vec<_> = visible
        .iter()
        .filter(|b| b.project.as_deref() == Some(project))
        .collect();
    let mut changed = false;
    let mut index = 0;
    while index < review.assessments.len() {
        let assessment = &review.assessments[index];
        let valid = match &assessment.target {
            BeliefTarget::Existing { belief_id } => visible.iter().any(|b| b.id == *belief_id),
            BeliefTarget::Candidate { candidate_key } => review
                .candidates
                .iter()
                .any(|c| matches!(c,Candidate::Belief{key,..} if key==candidate_key)),
        };
        if valid {
            index += 1;
            continue;
        }
        println!("Assessment {} has no matching belief. Procedures cannot be assessed as beliefs.\nTarget {}\n{}",index+1,serde_json::to_string(&assessment.target)?,preview_text(&assessment.rationale));
        for &i in &assessment.evidence_indices {
            if let Some(text) = row.experience.evidence.get(i) {
                println!("Evidence {i}  {}", preview_text(text));
            }
        }
        for item in row
            .experience
            .learning_items
            .iter()
            .chain(&review.extracted_items)
            .filter(|i| refers_to(assessment, i))
        {
            println!(
                "Source {}  {}",
                preview_text(&item.source_ref),
                preview_text(&item.statement)
            );
        }
        for (n, b) in choices.iter().enumerate() {
            println!("{}  {}  [{}]", n + 1, preview_text(&b.content), b.id);
        }
        let Some(answer) = prompt(
            "Choose a project belief by number, r to remove this assessment, Enter to cancel > ",
        )?
        else {
            return Ok(Historical::Cancelled);
        };
        if answer == "r" {
            for source in remove_assessment(&mut review, index) {
                println!("Source {} will be unresolved. Its extracted statement loses its last assessment.",preview_text(&source));
            }
        } else if answer.is_empty() {
            return Ok(Historical::Cancelled);
        } else if let Some(b) = answer
            .parse::<usize>()
            .ok()
            .and_then(|n| n.checked_sub(1))
            .and_then(|n| choices.get(n))
        {
            review.assessments[index].target = BeliefTarget::Existing { belief_id: b.id };
            index += 1;
        } else {
            println!("No such choice.");
            continue;
        }
        changed = true;
    }
    if !changed {
        return Ok(Historical::Absent);
    }
    review.reviewer = "mimir-operator".into();
    review.validate()?;
    show_prepared(row, &review)?;
    if prompt("Type approve to save these corrections, Enter to cancel > ")?.as_deref()
        == Some("approve")
    {
        Ok(Historical::Approved(Box::new(review)))
    } else {
        Ok(Historical::Cancelled)
    }
}

fn refers_to(assessment: &Assessment, item: &LearningItem) -> bool {
    item.id.is_some_and(|id| assessment.item_ids.contains(&id))
        || item
            .key
            .as_ref()
            .is_some_and(|key| assessment.item_keys.contains(key))
}

fn remove_assessment(review: &mut Review, index: usize) -> Vec<String> {
    let removed = review.assessments.remove(index);
    let mut changed = Vec::new();
    for coverage in &mut review.source_coverage {
        if coverage.status == CoverageStatus::Complete
            && review.extracted_items.iter().any(|item| {
                item.source_ref == coverage.source_ref
                    && refers_to(&removed, item)
                    && !review
                        .assessments
                        .iter()
                        .any(|other| refers_to(other, item))
            })
        {
            coverage.status = CoverageStatus::Unresolved;
            coverage.reason.push_str(" An assessment with an invalid target was removed. Extracted statements still need assessment.");
            changed.push(coverage.source_ref.clone());
        }
    }
    changed
}

pub(super) fn correct_pattern_assessments(arguments: &Value, fault: &Fault) -> Option<Value> {
    let [Segment::Key(review_field), Segment::Key(assessments), Segment::Index(index), Segment::Key(target), Segment::Key(key)] =
        fault.path.as_slice()
    else {
        return None;
    };
    if fault.code != Code::MissingReference
        || review_field != "review"
        || assessments != "assessments"
        || target != "target"
        || key != "candidate_key"
    {
        return None;
    }
    let mut review: Review = serde_json::from_value(arguments["review"].clone()).ok()?;
    let uses_pattern = |assessment: &Assessment| {
        let BeliefTarget::Candidate { candidate_key } = &assessment.target else {
            return false;
        };
        review.candidates.iter().any(
            |candidate| matches!(candidate, Candidate::Pattern { key, .. } if key == candidate_key),
        )
    };
    if !uses_pattern(review.assessments.get(*index)?) {
        return None;
    }
    let removals: Vec<_> = review
        .assessments
        .iter()
        .enumerate()
        .filter_map(|(index, assessment)| uses_pattern(assessment).then_some(index))
        .collect();
    for index in removals.into_iter().rev() {
        remove_assessment(&mut review, index);
    }
    let mut corrected = arguments.clone();
    corrected["review"] = serde_json::to_value(review).ok()?;
    Some(corrected)
}

fn announce_confirmed(
    settings: &config::RuntimeConfig,
    directory: &Path,
    review: &DeferredReview,
    human: bool,
) {
    if let Err(error) = notification::review_recovered(settings, directory, review) {
        eprintln!("The review was confirmed. The recovery email could not be queued: {error:#}");
    }
    if human {
        println!(
            "PostgreSQL confirmed the review for source revision {}.",
            review.revision
        );
    } else {
        let result = json!({"status":"confirmed","experience_id":review.id,"experience_revision":review.revision});
        println!("{result}");
    }
}

pub(super) fn dialogue_text(message: &super::interaction::Message) -> String {
    use super::interaction::Message;
    match message {
        Message::Question {
            context, question, ..
        } => format!("{context}\n{question}"),
        Message::Obstacle {
            reason,
            requested_remedy,
            ..
        } => format!("{reason}\n{requested_remedy}"),
        _ => "The judge did not provide a question.".into(),
    }
}

#[cfg(test)]
mod historical_tests {
    use super::*;

    #[test]
    fn only_the_last_assessment_removal_reopens_coverage() {
        let assessment = json!({
            "target":{"candidate_key":"procedure"}, "scope":"fixture", "rubric":"fixture",
            "correctness":{"value":null,"weight":0}, "usefulness":{"value":null,"weight":0},
            "evidence_indices":[0],"item_keys":["k"],"rationale":"unverified"
        });
        let mut other = assessment.clone();
        other["target"] = json!({"belief_id":Uuid::new_v4()});
        let mut review: Review = serde_json::from_value(json!({
            "experience_id":Uuid::new_v4(),"experience_revision":1,"reviewer":"fixture",
            "rationale":"assess the suggestion",
            "assessments":[assessment,other],
            "extracted_items":[{"key":"k","kind":"suggestion","source_ref":"s","actor":"user",
                "statement":"Check the receipt.","conditions":"After the save."}],
            "source_coverage":[{"source_ref":"s","status":"complete","reason":"covered"}]
        }))
        .unwrap();
        let before = serde_json::to_value(&review).unwrap();
        assert!(remove_assessment(&mut review, 0).is_empty());
        assert_eq!(
            serde_json::to_value(&review.assessments[0]).unwrap(),
            before["assessments"][1]
        );
        assert_eq!(review.source_coverage[0].status, CoverageStatus::Complete);
        assert_eq!(remove_assessment(&mut review, 0), ["s"]);
        assert_eq!(review.source_coverage[0].status, CoverageStatus::Unresolved);
        assert_eq!(
            serde_json::to_value(&review.extracted_items).unwrap(),
            before["extracted_items"]
        );
    }
}
