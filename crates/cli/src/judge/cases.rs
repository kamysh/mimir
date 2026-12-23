use super::state::{DeferredReview, RepairCase};
use anyhow::{Context, Result};
use mimir_core::{config::DatabaseConfig, db};
use tokio_postgres::Client;
use uuid::Uuid;

pub(super) enum Storage {
    Database,
    #[cfg(test)]
    Fixture,
}

impl Storage {
    pub async fn connect(self, database: &DatabaseConfig) -> Result<Option<Client>> {
        match self {
            Self::Database => connect(database).await.map(Some),
            #[cfg(test)]
            Self::Fixture => Ok(None),
        }
    }
}

#[derive(Debug)]
pub(super) struct Access;
impl std::fmt::Display for Access {
    fn fmt(&self, fmt: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(fmt, "Could not access the PostgreSQL review repair cases")
    }
}
impl std::error::Error for Access {}

pub(super) async fn connect(database: &DatabaseConfig) -> Result<Client> {
    db::connect(database).await.context(Access)
}

// The case is also the durable request to notify the operator. The watcher
// hands it to the deduplicating mail outbox, including after a restart.
pub(super) async fn open(
    client: &Client,
    id: Uuid,
    revision: i64,
    case: &RepairCase,
) -> Result<Option<RepairCase>> {
    let row = client
        .query_opt(
            "WITH source AS (SELECT id, COALESCE(queued_revision,revision) AS revision FROM mimir_experiences
         WHERE id = $1 AND COALESCE(queued_revision,revision) = $2 AND (reviewed_revision < COALESCE(queued_revision,revision) OR $3::jsonb->>'remedy' = 'answer_question') FOR SHARE)
         INSERT INTO mimir_review_repair_cases (experience_id, source_revision, remedy)
         SELECT id, revision, CASE WHEN $3::jsonb ? 'dialogue'
           THEN $3::jsonb || jsonb_build_object('question_id', gen_random_uuid()) ELSE $3::jsonb END FROM source
         ON CONFLICT (experience_id, source_revision) DO UPDATE SET remedy=
           CASE WHEN mimir_review_repair_cases.remedy->'dialogue'=EXCLUDED.remedy->'dialogue'
             AND mimir_review_repair_cases.remedy ? 'question_id'
           THEN EXCLUDED.remedy || jsonb_build_object('question_id', mimir_review_repair_cases.remedy->'question_id')
           ELSE EXCLUDED.remedy END
         WHERE mimir_review_repair_cases.remedy IS DISTINCT FROM EXCLUDED.remedy
         RETURNING remedy",
            &[&id, &revision, &serde_json::to_value(case)?],
        )
        .await?;
    row.map(|row| serde_json::from_value(row.get(0)))
        .transpose()
        .map_err(Into::into)
}

pub(super) async fn lookup(
    database: &DatabaseConfig,
    id: Uuid,
    revision: i64,
) -> Result<Option<DeferredReview>> {
    let client = db::connect(database).await?;
    let row = client.query_opt("SELECT remedy FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=$2", &[&id, &revision]).await?;
    row.map(|row| {
        Ok(DeferredReview {
            id,
            revision,
            repair: Some(serde_json::from_value(row.get(0))?),
        })
    })
    .transpose()
}

pub(super) async fn answers(
    client: &Client,
    id: Uuid,
    revision: i64,
) -> Result<Vec<serde_json::Value>> {
    let row = client.query_opt("SELECT remedy FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=$2", &[&id, &revision]).await?;
    row.map(|row| serde_json::from_value::<RepairCase>(row.get(0)).map(|case| case.answers))
        .transpose()
        .map(|answers| answers.unwrap_or_default())
        .map_err(Into::into)
}

pub(super) struct SavedAnswer {
    review: DeferredReview,
    pub updated: DeferredReview,
}
impl SavedAnswer {
    pub fn review(&self) -> &DeferredReview {
        &self.review
    }
}

pub(super) async fn answer(
    client: &Client,
    selection: &super::mailbox::Selection,
    answer: String,
) -> Result<SavedAnswer> {
    let held = &selection.held;
    let original = held
        .repair
        .as_ref()
        .context("The question is no longer available")?;
    let question = original
        .dialogue
        .as_ref()
        .context("This question has already been answered")?;
    anyhow::ensure!(
        super::lifecycle::admit(original.phase(), super::lifecycle::Request::Answer)
            == super::lifecycle::Effect::RecordAnswer
            && !answer.trim().is_empty(),
        "Reopen the current question and supply a nonempty answer."
    );
    let mut updated = original.clone();
    updated.answers.push(
        serde_json::json!({"question_id":original.question_id,"question":question,"answer":answer}),
    );
    updated.dialogue = None;
    let changed = client.execute("UPDATE mimir_review_repair_cases SET remedy=(remedy || jsonb_build_object('answers', $3::jsonb->'answers')) - 'dialogue' WHERE experience_id=$1 AND source_revision=$2 AND remedy->>'remedy'='answer_question' AND remedy->'question_id'=$4::jsonb->'question_id' AND remedy->'dialogue'=$4::jsonb->'dialogue' AND COALESCE(remedy->'answers', '[]'::jsonb)=COALESCE($4::jsonb->'answers', '[]'::jsonb) AND EXISTS (SELECT 1 FROM mimir_experiences WHERE id=$1 AND COALESCE(queued_revision,revision)=$2 AND project=$5 AND review_revision=$6 FOR SHARE)",
        &[&held.id, &held.revision, &serde_json::to_value(&updated)?, &serde_json::to_value(original)?, &selection.project, &selection.prior_review]).await?;
    anyhow::ensure!(changed == 1, "The question changed while you were answering. Reopen the repair to read the current question.");
    Ok(SavedAnswer {
        review: held.clone(),
        updated: DeferredReview {
            repair: Some(updated),
            ..held.clone()
        },
    })
}

pub(super) async fn list(
    client: &Client,
    project: &Option<String>,
) -> Result<Vec<(DeferredReview, i64, i64)>> {
    let rows = client
        .query(
            "SELECT c.experience_id, c.source_revision, c.remedy, COALESCE(e.queued_revision,e.revision), e.reviewed_revision
        FROM mimir_review_repair_cases c JOIN mimir_experiences e ON e.id=c.experience_id
        WHERE $1::text IS NULL OR e.project=$1",
            &[project],
        )
        .await?;
    rows.into_iter()
        .map(|row| {
            Ok((
                DeferredReview {
                    id: row.get(0),
                    revision: row.get(1),
                    repair: Some(serde_json::from_value(row.get(2))?),
                },
                row.get(3),
                row.get(4),
            ))
        })
        .collect()
}

/// Release only the observed handoff. Preserve earlier answers as evidence
/// without the question ID that would reserve a draft for the operator.
pub(super) async fn release_obsolete_request(client: &Client, held: &DeferredReview) -> Result<()> {
    let Some(case) = held.repair.as_ref().filter(|c| c.obsolete_request()) else {
        return Ok(());
    };
    let Some(row) = client.query_opt(
        "SELECT remedy FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=$2",
        &[&held.id, &held.revision]).await? else {return Ok(())};
    let raw: serde_json::Value = row.try_get(0)?;
    anyhow::ensure!(
        serde_json::from_value::<RepairCase>(raw.clone())? == *case,
        "Review case changed during handoff recovery"
    );
    let sql = if case.answers.is_empty() {
        "DELETE FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=$2 AND remedy=$3"
    } else {
        "UPDATE mimir_review_repair_cases SET remedy=jsonb_set(remedy - 'dialogue' - 'question_id','{remedy}',to_jsonb('answer_question'::text))
         WHERE experience_id=$1 AND source_revision=$2 AND remedy=$3"
    };
    anyhow::ensure!(
        client
            .execute(sql, &[&held.id, &held.revision, &raw])
            .await?
            == 1,
        "Review case changed during handoff recovery"
    );
    Ok(())
}

pub(super) async fn close(client: &Client, case: &DeferredReview) -> Result<()> {
    // Compare the original JSON on deletion. Re-encoding a legacy case can
    // introduce default fields. A concurrent replacement must survive cleanup.
    let Some(row) = client.query_opt(
        "SELECT remedy FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=$2",
        &[&case.id, &case.revision]).await? else { return Ok(()); };
    let raw: serde_json::Value = row.try_get(0)?;
    if Some(&serde_json::from_value::<RepairCase>(raw.clone())?) == case.repair.as_ref() {
        client.execute("DELETE FROM mimir_review_repair_cases WHERE experience_id=$1 AND source_revision=$2 AND remedy=$3",
            &[&case.id, &case.revision, &raw]).await?;
    }
    Ok(())
}

/// Reopen only a recorded obstruction that the current handler actually fixes.
/// Keep the case for outcome confirmation while omitting its queue exclusion.
pub(super) async fn handler_restored(client: &Client, case: &DeferredReview) -> Result<bool> {
    if let Some(repair) = &case.repair {
        if repair.remedy == super::state::Remedy::RestoreClient && repair.detail == OLD_SEARCH_ERROR
        {
            let Some(trace) = latest_attempt(client, case).await? else {
                return Ok(false);
            };
            let row = client.query_opt("SELECT project FROM mimir_experiences WHERE id=$1 AND COALESCE(queued_revision,revision)=$2 AND reviewed_revision<$2", &[&case.id,&case.revision]).await?;
            return Ok(row.is_some_and(|r| restored_search(&trace, r.get(0))));
        }
    }
    if case
        .repair
        .as_ref()
        .is_some_and(|r| r.remedy == super::state::Remedy::ChooseBackend)
    {
        return Ok(latest_attempt(client, case)
            .await?
            .as_ref()
            .is_some_and(super::window::restored));
    }
    if !case
        .repair
        .as_ref()
        .is_some_and(|r| r.remedy == super::state::Remedy::EditReview)
    {
        return Ok(false);
    }
    Ok(latest_attempt(client, case)
        .await?
        .is_some_and(|t| restored_transcript(&t)))
}

pub(super) async fn latest_attempt(
    client: &Client,
    case: &DeferredReview,
) -> Result<Option<serde_json::Value>> {
    let row = client
        .query_opt(
            "SELECT t.transcript FROM mimir_failed_review_transcripts t
         JOIN mimir_experiences e ON e.id=t.experience_id
         WHERE t.experience_id=$1 AND t.source_revision=$2
           AND COALESCE(e.queued_revision,e.revision)=$2 AND e.reviewed_revision < COALESCE(e.queued_revision,e.revision)
         ORDER BY t.created_at DESC,t.id DESC FETCH FIRST 1 ROW ONLY",
            &[&case.id, &case.revision],
        )
        .await?;
    Ok(row.map(|row| row.get(0)))
}

// This wording was emitted by the old client before decoding the error body.
// It authorizes a fresh bounded read, never a replay of a recorded mutation.
const OLD_SEARCH_ERROR: &str = "MCP tool returned an unclassified isError result";

fn restored_search(trace: &serde_json::Value, project: &str) -> bool {
    let Some([.., request, error]) = trace["events"].as_array().map(Vec::as_slice) else {
        return false;
    };
    let args = &request["detail"];
    request["kind"] == "tool_request"
        && error["kind"] == "tool_error"
        && request["tool"].as_str().is_some_and(super::mcp::search)
        && error["tool"] == request["tool"]
        && error["detail"] == OLD_SEARCH_ERROR
        && args["project"] == project
        && args["context"]
            .as_str()
            .is_some_and(|s| !s.trim().is_empty())
        && args
            .get("limit")
            .is_none_or(|v| v.as_u64().is_some_and(|n| n > super::mcp::SEARCH_CAP))
}

fn restored_transcript(transcript: &serde_json::Value) -> bool {
    let Some(events) = transcript["events"].as_array() else {
        return false;
    };
    let [.., previous, last] = events.as_slice() else {
        return false;
    };
    if previous["kind"] == "automatic_review_correction" {
        // The old shortcut emitted its result directly. The corrected loop
        // records a tool_request before submission and feeds the reply back.
        return last["kind"] == "tool_result"
            && last["tool"] == "review_experience"
            && last["detail"]["status"] == "needs_correction";
    }
    if previous["kind"] == "tool_request"
        && previous["tool"] == "explain_belief"
        && last["kind"] == "tool_rejection"
        && last["tool"] == "explain_belief"
        && matches!(
            last["detail"].as_str(),
            Some("invalid explain limit" | "missing explain offset")
        )
    {
        let args = &previous["detail"];
        return args["id"]
            .as_str()
            .is_some_and(|id| id.parse::<Uuid>().is_ok())
            && args
                .get("limit")
                .is_none_or(|v| v.as_u64().is_some_and(|n| n > 0))
            && args.get("offset").is_none_or(|v| v.as_u64().is_some());
    }
    false
}

/// Judge obligations shared by the browser, daily report and mail worker.
/// Quiet cases still own their recovery notification until the owner settles it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Disposition {
    Actionable,
    Quiet,
    Obsolete,
}

fn delivery(phase: super::lifecycle::Phase) -> Disposition {
    use super::lifecycle::{mail, Mail};
    match mail(phase) {
        Mail::Remind => Disposition::Actionable,
        Mail::Quiet => Disposition::Quiet,
        Mail::Withdraw => Disposition::Obsolete,
    }
}

#[cfg(test)]
fn classify(case: &RepairCase, current: bool, reviewed: bool) -> Disposition {
    use super::lifecycle::{restore, source};
    delivery(restore(source(current, reviewed), case.reason(), false))
}

pub(super) async fn disposition(
    client: &Client,
    held: &DeferredReview,
    revision: i64,
    reviewed: i64,
) -> Result<Disposition> {
    Ok(delivery(
        super::lifecycle::observe(client, held, revision, reviewed).await?,
    ))
}

pub(super) async fn actionable(client: &Client) -> Result<Vec<DeferredReview>> {
    let mut current = Vec::new();
    for (held, revision, reviewed) in list(client, &None).await? {
        if disposition(client, &held, revision, reviewed).await? == Disposition::Actionable {
            current.push(held);
        }
    }
    Ok(current)
}

#[test]
fn answered_questions_are_no_longer_actions() {
    use super::state::Remedy;
    let mut case = RepairCase::new(Remedy::AnswerQuestion, "Question", "Details".into());
    case.answers.push(serde_json::json!({"answer":"yes"}));
    assert_eq!(classify(&case, true, false), Disposition::Quiet);
    assert_eq!(classify(&case, true, true), Disposition::Quiet);
    assert_eq!(classify(&case, false, false), Disposition::Obsolete);
}

#[cfg(test)]
mod tests {
    #[test]
    fn restored_search_requires_the_final_matching_unbounded_read() {
        let req = serde_json::json!({"kind":"tool_request","tool":"query_learning_context","detail":{"project":"fixture","context":"text"}});
        let err = serde_json::json!({"kind":"tool_error","tool":"query_learning_context","detail":super::OLD_SEARCH_ERROR});
        let trace = serde_json::json!({"events":[req,err]});
        assert!(super::restored_search(&trace, "fixture"));
        assert!(!super::restored_search(&trace, "other"));
        for (field, value) in [
            ("/events/0/tool", "review_experience"),
            ("/events/1/tool", "query_document"),
            ("/events/1/detail", "new failure"),
            ("/events/0/detail/context", " "),
        ] {
            let mut altered = trace.clone();
            *altered.pointer_mut(field).unwrap() = serde_json::json!(value);
            assert!(!super::restored_search(&altered, "fixture"));
        }
        let mut bounded = trace.clone();
        bounded["events"][0]["detail"]["limit"] = serde_json::json!(5);
        assert!(!super::restored_search(&bounded, "fixture"));
        let later = serde_json::json!({"events":[req,err,{}]});
        assert!(!super::restored_search(&later, "fixture"));
    }

    use super::restored_transcript;
    use serde_json::json;

    #[test]
    fn reopens_only_failures_handled_by_the_repaired_protocol() {
        let auto = json!({"kind":"automatic_review_correction"});
        let rejection = json!({"kind":"tool_result","tool":"review_experience",
            "detail":{"status":"needs_correction"}});
        assert!(restored_transcript(&json!({"events":[auto,rejection]})));
        let request = json!({"kind":"tool_request","tool":"review_experience","detail":{}});
        assert!(!restored_transcript(
            &json!({"events":[auto,request,rejection]})
        ));
        assert!(!restored_transcript(&json!({"events":[auto,
            {"kind":"tool_result","tool":"review_experience","detail":{"status":"needs_input"}}]})));
        assert!(!restored_transcript(
            &json!({"events":[auto,rejection,{"kind":"model_done"}]})
        ));
        for args in [
            json!({"id":"6892c700-72c9-40c4-95b2-fa7f8afcf09c"}),
            json!({"id":"6892c700-72c9-40c4-95b2-fa7f8afcf09c","limit":21,"offset":0}),
        ] {
            let request = json!({"kind":"tool_request","tool":"explain_belief","detail":args});
            let rejection = json!({"kind":"tool_rejection","tool":"explain_belief",
                "detail":"invalid explain limit"});
            assert!(restored_transcript(&json!({"events":[request,rejection]})));
            for invalid in [json!(0), json!(-1), json!("all"), json!(null)] {
                let mut changed = request.clone();
                changed["detail"]["limit"] = invalid;
                assert!(!restored_transcript(&json!({"events":[changed,rejection]})));
            }
        }
    }
}
