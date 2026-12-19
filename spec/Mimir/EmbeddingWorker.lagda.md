# Who owns a local embedding request?

Both executables recognise `--mimir-local-embedding-worker` as the first
argument before parsing any public command. The worker reads a single JSON
object through end of input. It needs a text array and a nonempty hexadecimal
download key. The cache path and batch size are optional. With a batch size
of zero, reject the request before loading the model. An absent size means
all texts in one batch. A malformed object must never fall through to the
normal database startup path.

The private command remains available to a caller that writes one JSON
object. It forwards a job to the same [shared slot](SharedEncoder.lagda.md)
as the CLI, watcher and MCP server. The internal service invocation
`--mimir-local-embedding-service` acquires the exclusive owner lock before
opening the two user-private queues. A losing starter exits without
loading weights. A caller writes one request and closes its write half.
The service sends one response. After 15 seconds without a job the
owner exits, releasing the model, sockets and lock.

Suppose two sessions submit a query and one disconnects. Killing the
owner would also fail the other session. Close only the cancelled
connection. The service owns its partial downloads. A lost connection
permits a single retry while a definitive provider error ends the request.
A retry never publishes anything from the interrupted attempt.

For two input texts accept exactly two vectors of 768 finite components.
A successful exit with one vector still fails the request. The child has no
database operation. Returning vectors leaves publication to the calling
workflow. JSON decoding, finite component classification and operating
system outcomes are input observations.

A client launching a missing service must execute its own binary image.
A compatible owner may already exist. In that case the protocol version,
model revision and exact output contract decide reuse. An executable
path alone cannot identify either the protocol or the loaded weights.

```agda
{-# OPTIONS --safe #-}
module Mimir.EmbeddingWorker where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Char using (Char; isHexDigit)
open import Data.List using (List; []; _∷_; length)
open import Data.Bool.ListAction using (all)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text)

data Invocation : Set where publicCommand privateWorker privateService : Invocation
data Input : Set where
  malformed : Input
  request : List Text → Maybe ℕ → Maybe Text → Text → Input
data Route : Set where
  ordinary refused acquireOwner : Route
  load : List Text → Maybe ℕ → Maybe Text → Text → Route

route : Invocation → Input → Route
route publicCommand _ = ordinary
route privateService _ = acquireOwner
route privateWorker malformed = refused
route privateWorker (request texts (just zero) cache key) = refused
route privateWorker (request texts batch cache []) = refused
route privateWorker (request texts batch cache key@(_ ∷ _)) with all isHexDigit key
... | true = load texts batch cache key
... | false = refused

zeroNeverLoads : ∀ texts cache key →
  route privateWorker (request texts (just zero) cache key) ≡ refused
zeroNeverLoads texts cache key = refl

data Outcome : Set where
  cancelled pipeError nonzeroExit invalidJSON : Outcome
  exited : List (List Bool) → Outcome
data Action : Set where sendAndDrain disconnect retry accept reject : Action

validRow : List Bool → Bool
validRow row = (length row ≡ᵇ 768) ∧ all (λ b → b) row

decision : ℕ → Outcome → Action
decision n (exited rows) with (length rows ≡ᵇ n) ∧ all validRow rows
... | true = accept
... | false = reject
decision _ _ = reject

owned : ℕ → Outcome → List Action
owned n cancelled = disconnect ∷ reject ∷ []
owned n pipeError = disconnect ∷ retry ∷ []
owned n outcome = decision n outcome ∷ []

attempt : ℕ → Outcome → Outcome → List Action
attempt n pipeError next =
  sendAndDrain ∷ disconnect ∷ retry ∷ sendAndDrain ∷ decision n next ∷ []
attempt n first _ = sendAndDrain ∷ owned n first

cancelIsLocal : ∀ n next → attempt n cancelled next ≡
  sendAndDrain ∷ disconnect ∷ reject ∷ []
cancelIsLocal n next = refl

boundedRecovery : ∀ n next → attempt n pipeError next ≡
  sendAndDrain ∷ disconnect ∷ retry ∷ sendAndDrain ∷ decision n next ∷ []
boundedRecovery n next = refl
```

## Which version computes an embedding after an upgrade?

On Linux a client can keep the same MCP connection for days. Suppose its
server started with version A. An installer replaces the executable with B
while the connection stays open. The next local search in that session
must still launch A if there is no compatible owner. A new session
launches B when it needs to start the service. If the service is already
running, both use the same slot. The laws below compare launches when
a replacement is necessary. The slot rules govern reuse.

Looking up the old filename can fail after replacement. Reopening the
installation path could instead run B with A's private request format.
Requiring every client to reconnect would interrupt work. Use the Linux
process link /proc/self/exe directly at launch. Resolving the link into
a string first can yield a deleted filename. Launching the link uses the
running image. The starter reaps that process when it exits.
This requires an accessible process filesystem. If launching fails,
surface the provider failure and keep the semantic search unavailable.
Never retry with an unverified installed image or claim a lexical match
proves that embeddings worked.

An upgrade changes only the image available to future sessions. The
operating system's ability to execute the process link and the model's
outcome are observations. Holding these fixed isolates the effect of any
sequence of installations. A model error before replacement is still an
error afterwards. In an upgrade test, require a performed semantic search
and a matching result over the same stored evidence on each connection.

```agda
module Upgrade (Image : Set) where
  record Session : Set where
    constructor running
    field
      installed parent : Image
  open Session

  connect : Image → Session
  connect image = running image image

  install : Session → List Image → Session
  install session [] = session
  install session (next ∷ rest) = install (running next (parent session)) rest

  launch : Session → Bool → Maybe Image
  launch session true = just (parent session)
  launch session false = nothing

```

Start with image A and install B and C without reconnecting. `install` changes the
installed field but retains the parent. `sameWorker` strips away successive
installations. A new connection uses C. An unavailable parent fails explicitly
through `noFallback`. The last theorem compares the same observation function on
both sides. It cannot establish provider health or a binary’s availability.

```agda
  sameWorker : ∀ session upgrades available →
    launch (install session upgrades) available ≡ launch session available
  sameWorker session [] available = refl
  sameWorker session (next ∷ rest) false = refl
  sameWorker session (next ∷ rest) true = sameWorker (running next (parent session)) rest true

  newSessionUsesInstallation : ∀ session upgrades →
    launch (connect (installed (install session upgrades))) true ≡
    just (installed (install session upgrades))
  newSessionUsesInstallation session upgrades = refl

  noFallback : ∀ session upgrades → launch (install session upgrades) false ≡ nothing
  noFallback session upgrades = refl

  run : (Image → Outcome) → ℕ → Maybe Image → List Action
  run observe count nothing = reject ∷ []
  run observe count (just image) = owned count (observe image)

  preservesResult : ∀ session upgrades available observe count →
    run observe count (launch (install session upgrades) available) ≡
    run observe count (launch session available)
  preservesResult session upgrades available observe count
    rewrite sameWorker session upgrades available = refl
```
