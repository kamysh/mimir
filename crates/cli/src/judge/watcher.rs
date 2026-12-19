//! JudgeHostProtocol: subscribe before querying, continue immediately after
//! successful work, and reconnect automatically after a database outage.
use super::{
    config, config_events::ConfigEvents, record_startup_failure, recovery::Next, run_once,
    UNAVAILABLE,
};
use mimir_core::db::WorkSubscription;
use std::{
    io::ErrorKind,
    path::{Path, PathBuf},
    time::Duration,
};
use tokio::signal::unix::{signal, Signal, SignalKind};

// Approved resource pacing: roughly 12 retries/minute, at most five seconds
// of additional recovery detection delay. Never expires a running operation.
const DATABASE_RETRY_INTERVAL: Duration = Duration::from_secs(5);

struct VectorRepair(tokio::task::JoinHandle<()>);

impl VectorRepair {
    fn start(path: Option<PathBuf>) -> Self {
        Self(tokio::spawn(async move {
            let mut impaired = false;
            loop {
                let result = match config::load(path.as_deref()) {
                    Ok(settings) => {
                        mimir_core::MimirService::maintain_local_vectors(&settings.core).await
                    }
                    Err(error) => Err(error),
                };
                match result {
                    Ok(n) => {
                        if n > 0 {
                            eprintln!("Restored {n} missing or stale belief vectors.");
                        }
                        impaired = false;
                    }
                    Err(error) => {
                        if !impaired {
                            eprintln!(
                                "Semantic index impaired. Automatic recovery will retry. {error:#}"
                            );
                        }
                        impaired = true;
                    }
                }
                tokio::time::sleep(Duration::from_secs(60)).await;
            }
        }))
    }
}

impl Drop for VectorRepair {
    fn drop(&mut self) {
        self.0.abort();
    }
}

#[derive(Default)]
struct DatabaseEpisode {
    reported: bool,
}

impl DatabaseEpisode {
    fn failed(&mut self) -> bool {
        let first = !self.reported;
        self.reported = true;
        first
    }

    fn confirmed(&mut self, ready: bool) -> bool {
        if ready && self.reported {
            self.reported = false;
            true
        } else {
            false
        }
    }
}

pub(super) fn temporary_database_failure(error: &anyhow::Error) -> bool {
    error.chain().any(|cause| {
        cause
            .downcast_ref::<tokio_postgres::Error>()
            .is_some_and(|error| {
                error.is_closed()
                    || error.code().is_some_and(|code| {
                        matches!(
                            code.code(),
                            "08001" | "08003" | "08006" | "57P01" | "57P02" | "57P03" | "53300"
                        )
                    })
            })
            || cause.downcast_ref::<std::io::Error>().is_some_and(|error| {
                matches!(
                    error.kind(),
                    ErrorKind::ConnectionRefused
                        | ErrorKind::ConnectionReset
                        | ErrorKind::ConnectionAborted
                        | ErrorKind::NotConnected
                        | ErrorKind::BrokenPipe
                        | ErrorKind::NetworkDown
                        | ErrorKind::NetworkUnreachable
                        | ErrorKind::HostUnreachable
                        | ErrorKind::TimedOut
                        | ErrorKind::UnexpectedEof
                )
            })
    })
}

fn record_outage(config: Option<&Path>, state_dir: Option<&Path>, error: &anyhow::Error) {
    record_startup_failure(
        config,
        state_dir,
        "database_unavailable",
        error,
        Some("reconnecting_database"),
    );
    eprintln!("PostgreSQL is unavailable; Mimir will retry the connection: {error:#}");
    database_notice(config, state_dir, Some(&format!("{error:#}")));
}

fn database_notice(config: Option<&Path>, state_dir: Option<&Path>, failure: Option<&str>) {
    if let Ok(directory) = super::state::resolve(state_dir) {
        if let Err(error) = super::notification::database_event(config, &directory, failure) {
            eprintln!("Cannot enqueue the database status email: {error:#}");
        }
    }
    if let Ok(settings) = config::load(config) {
        let message = match failure {
            Some(reason) => {
                format!("PostgreSQL unavailable; automatic reconnection active: {reason}")
            }
            None => "PostgreSQL connection restored; database readback confirmed.".into(),
        };
        if let Err(error) = settings
            .operations
            .logging
            .prepare()
            .and_then(|()| settings.operations.logging.event("judge", &message))
        {
            eprintln!("Cannot save the database status to the operational log: {error:#}");
        }
    }
}

async fn configuration_change(events: &mut Option<ConfigEvents>) -> anyhow::Result<()> {
    match events {
        Some(events) => events.changed().await,
        None => std::future::pending().await,
    }
}

async fn disconnected(subscription: &mut WorkSubscription) -> anyhow::Error {
    loop {
        if let Err(error) = subscription.changed().await {
            return error;
        }
    }
}

async fn provider_reset(delay: Option<Duration>) {
    match delay {
        Some(delay) => tokio::time::sleep(delay).await,
        None => std::future::pending().await,
    }
}

// True when an operator action should also refresh the config and mail worker.
struct Stop {
    interrupt: Signal,
    terminate: Signal,
    requested: bool,
}
impl Stop {
    async fn wait(&mut self) {
        if !self.requested {
            tokio::select! {
                _ = self.interrupt.recv() => (),
                _ = self.terminate.recv() => (),
            }
            self.requested = true;
        }
    }
}

async fn wait_for_retry(
    stop: &mut Stop,
    mailbox: &mut super::mailbox::Mailbox,
    retry: &mut Signal,
    files: &mut Option<ConfigEvents>,
    reconnect: bool,
) -> bool {
    let delay = tokio::time::sleep(DATABASE_RETRY_INTERVAL);
    tokio::pin!(delay);
    loop {
        tokio::select! {
            biased;
            _ = stop.wait() => return false,
            _ = retry.recv() => return true,
            changed = configuration_change(files) => {
                if let Err(error) = changed {
                    eprintln!("Configuration events: {error:#}");
                    *files = None;
                }
                return true
            },
            _ = &mut delay, if reconnect => return false,
            Some(request) = mailbox.requests.recv() => {
                let _ = request.respond.send(super::mailbox::Reply::Refused("Watcher unavailable. Check configuration and database connectivity. No operation started.".into()));
            }
        }
    }
}

pub(super) struct WatchControls<'a> {
    stop: &'a mut Stop,
    pub retry: &'a mut Signal,
    pub files: &'a mut Option<ConfigEvents>,
}
pub(super) async fn refresh(controls: &mut Option<WatchControls<'_>>) {
    let Some(controls) = controls else {
        return std::future::pending().await;
    };
    tokio::select! {
        _ = controls.stop.wait() => {},
        _ = controls.retry.recv() => {},
        changed = configuration_change(controls.files) => {
            if let Err(error) = changed {
                eprintln!("Configuration events: {error:#}");
                *controls.files = None;
            }
        }
    }
}

pub(super) async fn run(config: Option<PathBuf>, state_dir: Option<PathBuf>) -> i32 {
    let (Ok(interrupt), Ok(terminate)) = (
        signal(SignalKind::interrupt()),
        signal(SignalKind::terminate()),
    ) else {
        eprintln!("Cannot listen for watcher shutdown.");
        return UNAVAILABLE;
    };
    let mut stop = Stop {
        interrupt,
        terminate,
        requested: false,
    };
    let path = match super::state::resolve(state_dir.as_deref()) {
        Ok(path) => path,
        Err(error) => {
            eprintln!("Judge state path: {error:#}");
            return UNAVAILABLE;
        }
    };
    let settings = match config::load(config.as_deref()) {
        Ok(settings) => settings,
        Err(error) => {
            eprintln!("Judge configuration: {error:#}");
            return super::INVALID_CONFIG;
        }
    };
    let mut mailbox_scope = super::mailbox::Scope::new(&settings, &path);
    let owner = match super::mailbox::claim(&settings, mailbox_scope.clone()).await {
        Ok(owner) => owner,
        Err(error) => {
            eprintln!("Judge endpoint: {error:#}");
            return UNAVAILABLE;
        }
    };
    let mut mailbox = super::mailbox::Mailbox::start(owner);
    // Recovery has its own clock. A quiet review inbox must not suspend
    // it and a burst of review events must not launch duplicate workers.
    let _repair = VectorRepair::start(config.clone());
    let mut _mail = super::notification::start_worker(config.clone(), state_dir.clone(), false);
    let mut retry = match signal(SignalKind::hangup()) {
        Ok(signal) => signal,
        Err(error) => {
            eprintln!("Cannot install the SIGHUP retry listener: {error}");
            return UNAVAILABLE;
        }
    };
    let mut files = match config::resolved_path(config.as_deref())
        .and_then(|path| ConfigEvents::new(&path))
    {
        Ok(events) => Some(events),
        Err(error) => {
            eprintln!("Cannot watch configuration edits: {error:#}. Correct the path/access problem and send SIGHUP to retry.");
            None
        }
    };
    let mut subscription: Option<WorkSubscription> = None;
    let mut session = super::recovery::Session::default();
    let mut outage = DatabaseEpisode::default();
    let mut request: Option<super::mailbox::RequestHandle> = None;
    loop {
        // A backlog can keep us scanning for hours. Consume configuration
        // and operator events between batches as well as during an idle wait.
        let refresh = tokio::select! {
            biased;
            _ = stop.wait() => {
                if let Some(queued) = request.take() {
                    let _ = queued.respond.send(super::mailbox::Reply::Refused("Watcher stopping. No operation started.".into()));
                }
                if let Err(error) = mailbox.shutdown().await { eprintln!("Failed to settle watcher requests: {error}"); return UNAVAILABLE; }
                return 0;
            },
            _ = retry.recv() => true,
            changed = configuration_change(&mut files) => {
                if let Err(error) = changed { eprintln!("Configuration events: {error:#}"); files = None; }
                true
            }
            _ = std::future::ready(()) => false,
        };
        if refresh {
            session.cycle.clear();
            subscription = None;
            _mail = super::notification::start_worker(config.clone(), state_dir.clone(), true);
        }
        let settings = match config::load(config.as_deref()) {
            Ok(settings) => settings,
            Err(error) => {
                record_startup_failure(
                    config.as_deref(),
                    state_dir.as_deref(),
                    "invalid_config",
                    &error,
                    None,
                );
                subscription = None;
                wait_for_retry(&mut stop, &mut mailbox, &mut retry, &mut files, false).await;
                continue;
            }
        };
        let scope = super::mailbox::Scope::new(&settings, &path);
        if mailbox_scope != scope {
            // All review slots have settled before the scope can change.
            // Keep the machine endpoint owned while updating its scope.
            mailbox.reconfigure(scope.clone());
            mailbox_scope = scope;
            subscription = None;
        }
        if subscription.is_none() {
            let subscribed = WorkSubscription::subscribe(&settings.core.database)
                .await
                .map_err(|error| {
                    let reason = if temporary_database_failure(&error) {
                        "database_unavailable"
                    } else {
                        "database_setup"
                    };
                    (reason, error)
                });
            match subscribed {
                Ok(listener) => {
                    subscription = Some(listener);
                }
                Err((reason, error)) => {
                    let reconnect = reason == "database_unavailable";
                    if reconnect {
                        if outage.failed() {
                            record_outage(config.as_deref(), state_dir.as_deref(), &error);
                        }
                    } else {
                        record_startup_failure(
                            config.as_deref(),
                            state_dir.as_deref(),
                            reason,
                            &error,
                            Some("awaiting_repair"),
                        );
                        eprintln!("Cannot start review work: {error:#}. Correct the prerequisite and edit the configuration or run `kill -HUP {}` to retry.", std::process::id());
                    }
                    if wait_for_retry(&mut stop, &mut mailbox, &mut retry, &mut files, reconnect)
                        .await
                    {
                        if let Ok(path) = config::resolved_path(config.as_deref()) {
                            files = ConfigEvents::new(&path).ok();
                        }
                        _mail = super::notification::start_worker(
                            config.clone(),
                            state_dir.clone(),
                            true,
                        );
                    }
                    continue;
                }
            }
        }
        // Every new subscription is followed by a pending-work query.
        let incarnation = mailbox.incarnation();
        let outcome = run_once(
            settings,
            path.clone(),
            &mut session,
            super::HostedBatch {
                subscription: subscription.as_mut().expect("subscribed before querying"),
                requests: &mut mailbox.requests,
                initial: request.take(),
                incarnation,
                watch_controls: Some(WatchControls {
                    stop: &mut stop,
                    retry: &mut retry,
                    files: &mut files,
                }),
            },
        )
        .await;
        if stop.requested {
            continue;
        }
        if outage.confirmed(outcome.database_ready) {
            eprintln!("PostgreSQL connection restored; database readback confirmed.");
            database_notice(config.as_deref(), state_dir.as_deref(), None);
        }
        if let Ok(path) = super::state::resolve(state_dir.as_deref()) {
            if let Ok(state) = super::state::State::owned(path) {
                let phase = match &outcome.next {
                    Next::Scan => "reviewing",
                    Next::Reload => "reloading_configuration",
                    Next::WorkEvent => "waiting_for_work",
                    Next::Provider(_) => "waiting_for_provider",
                    Next::Reconnect => "reconnecting_database",
                    Next::Correct { .. } => "awaiting_repair",
                };
                let _ = state.write_runtime(&serde_json::json!({"version":env!("CARGO_PKG_VERSION"),"pid":std::process::id(),"phase":phase,"needs_attention":outcome.degraded}));
            }
        }
        match outcome.next {
            Next::Scan => continue,
            Next::Reload => {
                session.cycle.clear();
                subscription = None;
                _mail = super::notification::start_worker(config.clone(), state_dir.clone(), true);
            }
            Next::Reconnect => {
                subscription = None;
                let error = anyhow::anyhow!(outcome.failure_detail.unwrap_or_else(|| {
                    "The database connection was lost during review work.".into()
                }));
                if outage.failed() {
                    record_outage(config.as_deref(), state_dir.as_deref(), &error);
                } else {
                    wait_for_retry(&mut stop, &mut mailbox, &mut retry, &mut files, true).await;
                }
            }
            Next::WorkEvent => {
                tokio::select! {
                    _ = stop.wait() => continue,
                    command = mailbox.requests.recv() => { request = command; },
                    changed = subscription.as_mut().expect("subscribed before querying").changed() => {
                        if let Err(error) = changed {
                            subscription = None;
                            if outage.failed() {
                                record_outage(config.as_deref(), state_dir.as_deref(), &error);
                            } else if wait_for_retry(&mut stop, &mut mailbox, &mut retry, &mut files, true).await {
                                _mail = super::notification::start_worker(config.clone(), state_dir.clone(), true);
                            }
                        }
                    },
                    _ = retry.recv() => { session.cycle.clear(); subscription = None; _mail = super::notification::start_worker(config.clone(), state_dir.clone(), true); },
                    changed = configuration_change(&mut files) => {
                        if let Err(error) = changed { eprintln!("Configuration events: {error:#}"); files = None; }
                        session.cycle.clear();
                        subscription = None;
                        _mail = super::notification::start_worker(config.clone(), state_dir.clone(), true);
                    }
                }
            }
            next @ (Next::Correct { .. } | Next::Provider(_)) => {
                let delay = match next {
                    Next::Provider(delay) => {
                        eprintln!(
                            "The provider supplied a reset time. Reviews resume in {delay:?}."
                        );
                        Some(delay)
                    }
                    Next::Correct { action, .. } => {
                        eprintln!("{action}");
                        None
                    }
                    _ => unreachable!(),
                };
                let (database_error, check_mail) = tokio::select! {
                    _ = stop.wait() => continue,
                    command = mailbox.requests.recv() => { request = command; (None, false) },
                    error = disconnected(subscription.as_mut().expect("subscribed before querying")) => (Some(error), false),
                    _ = retry.recv() => (None, true),
                    changed = configuration_change(&mut files) => {
                        if let Err(error) = changed {
                            eprintln!("Configuration events: {error:#}");
                            files = None;
                        }
                        (None, true)
                    },
                    _ = provider_reset(delay) => (None, false),
                };
                subscription = None;
                if let Some(error) = database_error {
                    if outage.failed() {
                        record_outage(config.as_deref(), state_dir.as_deref(), &error);
                    } else if !wait_for_retry(&mut stop, &mut mailbox, &mut retry, &mut files, true)
                        .await
                    {
                        continue;
                    }
                }
                if check_mail {
                    session.cycle.clear();
                    _mail =
                        super::notification::start_worker(config.clone(), state_dir.clone(), true);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_outage_reports_once_and_requires_confirmed_readback_to_recover() {
        let mut episode = DatabaseEpisode::default();
        assert!(!episode.confirmed(true), "startup health is not a recovery");
        assert!(episode.failed());
        for _ in 0..10_000 {
            assert!(!episode.failed(), "connection retries cannot flood logs");
            assert!(!episode.confirmed(false));
        }
        assert!(episode.confirmed(true));
        assert!(!episode.confirmed(true));
        assert!(episode.failed(), "a later outage is a new incident");
    }
}
