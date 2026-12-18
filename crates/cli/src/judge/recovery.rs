use super::state::{Remedy, RepairCase};
use mimir_core::learning::ExperienceState;
use std::{collections::VecDeque, time::Duration};
use uuid::Uuid;

#[derive(Debug)]
pub(super) struct ProviderReset(pub Duration);

impl ProviderReset {
    pub fn from_header(value: &str) -> Option<Self> {
        if let Ok(seconds) = value.parse::<u64>() {
            return Some(Self(Duration::from_secs(seconds)));
        }
        let date = chrono::DateTime::parse_from_rfc2822(value).ok()?;
        Some(Self(
            (date.to_utc() - chrono::Utc::now())
                .to_std()
                .unwrap_or_default(),
        ))
    }
}

impl std::fmt::Display for ProviderReset {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "The provider requested a wait of {:?}", self.0)
    }
}
impl std::error::Error for ProviderReset {}

#[derive(Clone, Debug)]
pub(super) enum Next {
    Scan,
    Reload,
    WorkEvent,
    Reconnect,
    Provider(Duration),
    Correct { code: &'static str, action: String },
}

#[derive(Clone, Debug)]
pub(super) enum Obstacle {
    Model(String, Option<Duration>),
    Tool(String),
    NoSubmission(String),
    Decision(RepairCase),
}

#[derive(Clone, Debug)]
pub(super) enum Task {
    Prepare,
    VerifySource,
    VerifyOutcome(Obstacle),
}

pub(super) enum Resolution {
    Requeue(Entry),
    Shared(Next),
    Repair(RepairCase),
}

impl Obstacle {
    pub fn after_pending_read(self, mut entry: Entry) -> Resolution {
        let case = match self {
            Self::Decision(case) => case,
            Self::Model(_, Some(delay)) => return Resolution::Shared(Next::Provider(delay)),
            _ if !entry.fresh => {
                entry.fresh = true;
                entry.task = Task::Prepare;
                return Resolution::Requeue(entry);
            }
            Self::Model(detail, None) => RepairCase::new(Remedy::ChooseBackend,
                "The judge stopped on a fresh attempt. Choose a working backend or restore its account.", detail),
            Self::Tool(detail) => RepairCase::new(Remedy::RestoreClient,
                "The review tool failed on a fresh attempt. Restore it or select a compatible MCP server.", detail),
            Self::NoSubmission(detail) => {
                let mut case = RepairCase::new(Remedy::EditReview,
                    "The judge returned no review. Retry from the original evidence to prepare a draft.", detail);
                case.missing_finding = true;
                case
            },
        };
        Resolution::Repair(case)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Preparation {
    Ordinary,
    Provisional,
    AfterAnswer,
}

#[derive(Clone, Debug)]
pub(super) struct Entry {
    pub id: Uuid,
    pub revision: i64,
    pub prior_review: i64,
    pub project: String,
    pub discussion: Option<Box<super::mailbox::Discussion>>,
    pub preparation: Preparation,
    pub fresh: bool,
    pub task: Task,
}

impl Entry {
    // Only preparation can use a confirmed pending row immediately.
    pub fn pending_resolution(&self) -> Option<Resolution> {
        match &self.task {
            Task::Prepare => None,
            Task::VerifySource => Some(Resolution::Requeue(Self {
                task: Task::Prepare,
                ..self.clone()
            })),
            Task::VerifyOutcome(obstacle) => {
                Some(obstacle.clone().after_pending_read(self.clone()))
            }
        }
    }

    // A failed initial read earns one verification turn. A failed
    // verification needs read access restored before any more model work.
    pub fn failed_read(&self, detail: String) -> Resolution {
        match self.task {
            Task::Prepare => Resolution::Requeue(Self { task: Task::VerifySource, ..self.clone() }),
            Task::VerifySource | Task::VerifyOutcome(_) => Resolution::Repair(RepairCase::new(
                Remedy::RestoreRead,
                "The review result could not be read. Restore source access and verify the revision.",
                detail,
            )),
        }
    }

    pub fn first(state: &ExperienceState) -> Self {
        Self {
            id: state.experience.id,
            revision: state.revision,
            prior_review: state.review_revision,
            project: state.experience.project.clone(),
            discussion: None,
            preparation: Preparation::Ordinary,
            fresh: false,
            task: Task::Prepare,
        }
    }

    pub fn pending(&self, row: &ExperienceState) -> bool {
        row.experience.id == self.id
            && row.experience.project == self.project
            && row.revision == self.revision
            && row.review_revision == self.prior_review
            && row.reviewed_revision < self.revision
    }
}

#[derive(Default)]
pub(super) struct Session {
    pub transcripts: super::transcript::Pending,
    pub ready: VecDeque<Entry>,
    pub retry_yielded: bool,
    pub cycle: mimir_core::judge_coordination::ReviewCycle,
    scope: Option<(String, u16, String, String, Option<String>)>,
}

impl Session {
    pub fn select_scope(&mut self, settings: &super::config::RuntimeConfig) {
        let db = &settings.core.database;
        let scope = (
            db.host.clone(),
            db.port,
            db.dbname.clone(),
            db.user.clone(),
            settings.judge.project.clone(),
        );
        if self.scope.as_ref() != Some(&scope) {
            self.ready.clear();
            self.cycle.clear();
            self.retry_yielded = false;
            self.scope = Some(scope);
        }
    }
}

#[test]
fn failed_reads_keep_the_pin_and_stop_after_verification() {
    let entry = Entry {
        id: Uuid::new_v4(),
        project: "test".into(),
        revision: 6,
        prior_review: 4,
        preparation: Preparation::Ordinary,
        discussion: None,
        fresh: true,
        task: Task::Prepare,
    };
    let Resolution::Requeue(mut verify) = entry.failed_read("offline".into()) else {
        panic!("missing verification")
    };
    assert!(matches!(verify.task, Task::VerifySource));
    let Some(Resolution::Requeue(retry)) = verify.pending_resolution() else {
        panic!("a restored source must return to the queue")
    };
    assert_eq!(
        (retry.id, retry.revision, retry.prior_review),
        (entry.id, entry.revision, entry.prior_review)
    );
    assert!(retry.pending_resolution().is_none());
    assert_eq!(
        (
            verify.id,
            verify.revision,
            verify.prior_review,
            verify.fresh
        ),
        (entry.id, entry.revision, entry.prior_review, entry.fresh)
    );
    for task in [
        Task::VerifySource,
        Task::VerifyOutcome(Obstacle::Tool("lost".into())),
    ] {
        verify.task = task;
        let Resolution::Repair(case) = verify.failed_read("read failed".into()) else {
            panic!("verification must stop")
        };
        assert!(matches!(case.remedy, Remedy::RestoreRead));
        assert_eq!(case.detail, "read failed");
    }
}
