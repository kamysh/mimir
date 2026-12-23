//! Contract 5. Only an independent judgment can promote a proposal.
use crate::learning::{Experience, Outcome, Review, Verdict};
use anyhow::{ensure, Result};
use serde::{Deserialize, Serialize};
use uuid::Uuid;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum Evidence {
    Measurement {
        metric: String,
        value: f64,
        unit: String,
        conditions: String,
    },
    Comparison {
        metric: String,
        baseline: f64,
        result: f64,
        unit: String,
        conditions: String,
    },
    Verification {
        property: String,
        method: String,
        expected: String,
        actual: String,
    },
    Failure {
        operation: String,
        error: String,
        diagnostic: String,
    },
    UserFeedback {
        decision: String,
        feedback: String,
    },
    Counterexample {
        claim: String,
        conditions: String,
        observation: String,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proposal {
    pub project: String,
    pub problem: String,
    pub conditions: Vec<String>,
    pub decision: String,
    pub reasoning: String,
    pub expectation: String,
    pub observation: String,
    pub outcome: Outcome,
    pub lesson: String,
    pub applicability: String,
    pub evidence: Vec<Evidence>,
    #[serde(default)]
    pub belief_ids: Vec<Uuid>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pattern_id: Option<Uuid>,
}

impl Proposal {
    pub fn into_experience<I>(self, id: I) -> Result<Experience<I>> {
        ensure!(
            self.outcome != Outcome::Unknown,
            "Report a completed success or failure"
        );
        ensure!(
            !self.conditions.is_empty() && !self.evidence.is_empty(),
            "Supply conditions and typed evidence"
        );
        fn check(value: &serde_json::Value, key: &str) -> Result<()> {
            match value {
                serde_json::Value::Object(o) => {
                    for (k, v) in o {
                        check(v, k)?;
                    }
                }
                serde_json::Value::Array(a) => {
                    for (i, v) in a.iter().enumerate() {
                        ensure!(!a[..i].contains(v), "Duplicate entry in {key}");
                        check(v, key)?;
                    }
                }
                serde_json::Value::String(s) => ensure!(!s.trim().is_empty(), "Blank {key}"),
                serde_json::Value::Null => {
                    ensure!(key == "pattern_id", "Expected a finite number for {key}")
                }
                _ => (),
            }
            Ok(())
        }
        check(&serde_json::to_value(&self)?, "experience")?;
        Ok(Experience {
            id,
            project: self.project.clone(),
            context: self.problem.clone(),
            action: self.decision.clone(),
            outcome: self.outcome,
            evidence: self
                .evidence
                .iter()
                .map(serde_json::to_string)
                .collect::<Result<_, _>>()?,
            belief_ids: self.belief_ids.clone(),
            pattern_id: self.pattern_id,
            learning_items: vec![],
            proposal: Some(Box::new(self)),
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Decision {
    Accept,
    Reinforce,
    Confirm,
    Contradict,
    Reject,
    Duplicate,
}

impl Review {
    pub fn discards(&self) -> bool {
        matches!(self.decision, Some(Decision::Reject | Decision::Duplicate))
    }
    pub fn check_decision(&self, source: &Experience) -> Result<()> {
        if source.proposal.is_none() && self.decision.is_none() {
            return Ok(());
        }
        self.check_action()?;
        if self.discards() {
            return Ok(());
        }
        ensure!(
            source.proposal.is_some(),
            "Only a structured proposal can be published"
        );
        if self.decision == Some(Decision::Reinforce) {
            ensure!(
                source.pattern_id.is_some() && source.outcome != Outcome::Unknown,
                "Reinforce requires a recorded pattern_id and observed success or failure"
            );
        }
        ensure!(
            self.evidence_index
                .is_some_and(|i| i < source.evidence.len()),
            "Cite one recorded evidence_index starting at zero"
        );
        Ok(())
    }

    pub fn check_action(&self) -> Result<()> {
        use Decision::*;
        ensure!(
            self.unresolved_items.is_empty()
                && self.links.is_empty()
                && self.candidate_links.is_empty()
                && self.candidate_feedback.is_empty()
                && self.assessments.is_empty()
                && self.extracted_items.is_empty()
                && self.superseded_beliefs.is_empty(),
            "Only one lesson decision is allowed"
        );
        if self.discards() {
            ensure!(
                !self.has_learning() && self.evidence_index.is_none(),
                "A discard has no learning changes or citation"
            );
            return Ok(());
        }
        ensure!(
            self.evidence_index.is_some(),
            "Cite one evidence_index starting at zero"
        );
        match self.decision {
            Some(Reinforce) => ensure!(
                self.candidates.is_empty() && self.feedback.is_empty(),
                "Reinforce cites evidence only. Omit candidates and feedback"
            ),
            Some(Accept) => ensure!(
                self.candidates.len() == 1 && self.feedback.is_empty(),
                "Accept exactly one belief or pattern"
            ),
            Some(d @ (Confirm | Contradict)) => {
                let expected = if d == Confirm {
                    Verdict::Support
                } else {
                    Verdict::Defeat
                };
                ensure!(
                    self.candidates.is_empty()
                        && self.feedback.len() == 1
                        && self.feedback[0].verdict == expected
                        && self.feedback[0].weight > 0.,
                    "Supply one matching positive-weight feedback entry"
                )
            }
            _ => anyhow::bail!("Supply a final decision"),
        }
        Ok(())
    }
}
