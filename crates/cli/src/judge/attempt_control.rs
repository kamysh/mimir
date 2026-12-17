//! Requests to the single owner from one running judge attempt.

use anyhow::{Context, Result};
use mimir_core::judge_coordination::{PublicationReply, Submission, Ticket};
use tokio::sync::{mpsc, oneshot, watch};

#[derive(Debug)]
pub(super) struct Superseded;

impl std::fmt::Display for Superseded {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("judge attempt has been retired")
    }
}

impl std::error::Error for Superseded {}

pub(super) enum Event {
    Result(Ticket, oneshot::Sender<bool>),
    Resume(Ticket, oneshot::Sender<bool>),
    Submit(Ticket, oneshot::Sender<Option<Submission>>),
    Reply(Submission, PublicationReply, oneshot::Sender<bool>),
}

pub(super) struct Control {
    ticket: Ticket,
    send: mpsc::Sender<Event>,
    stop: watch::Receiver<bool>,
    ready: bool,
    submitted: bool,
}

impl Control {
    pub(super) fn new(
        ticket: Ticket,
        send: mpsc::Sender<Event>,
        stop: watch::Receiver<bool>,
    ) -> Self {
        Self {
            ticket,
            send,
            stop,
            ready: false,
            submitted: false,
        }
    }

    async fn request<T>(&self, event: impl FnOnce(oneshot::Sender<T>) -> Event) -> Result<T> {
        let (send, received) = oneshot::channel();
        self.send.send(event(send)).await.map_err(|_| Superseded)?;
        received.await.context(Superseded)
    }

    pub(super) async fn stopped(&mut self) {
        let _ = self.stop.wait_for(|stop| *stop).await;
    }

    pub(super) fn stop_signal(&self) -> watch::Receiver<bool> {
        self.stop.clone()
    }

    pub(super) async fn result(&mut self) -> Result<()> {
        if self.submitted {
            // A confirmed review can still have already-buffered dialogue.
            // The submission gate remains closed.
            return Ok(());
        }
        let current = self
            .request(|reply| Event::Result(self.ticket.clone(), reply))
            .await?;
        self.ready = current;
        current.then_some(()).ok_or_else(|| Superseded.into())
    }

    pub(super) async fn resume(&mut self) -> Result<()> {
        if !self.ready {
            return Ok(());
        }
        let current = self
            .request(|reply| Event::Resume(self.ticket.clone(), reply))
            .await?;
        self.ready = false;
        current.then_some(()).ok_or_else(|| Superseded.into())
    }

    pub(super) async fn submit(&mut self) -> Result<Submission> {
        let submission = self
            .request(|reply| Event::Submit(self.ticket.clone(), reply))
            .await?
            .ok_or(Superseded)?;
        self.ready = false;
        self.submitted = true;
        Ok(submission)
    }

    pub(super) async fn reply(
        &mut self,
        submission: Submission,
        reply: PublicationReply,
    ) -> Result<()> {
        if !self
            .request(|received| Event::Reply(submission, reply, received))
            .await?
        {
            return Err(Superseded.into());
        }
        self.submitted = false;
        Ok(())
    }
}
