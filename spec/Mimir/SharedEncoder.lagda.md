# How many encoders may a user own?

All CLI processes, watchers and MCP sessions of a user share one local
slot. A session keeps its protocol connection across an upgrade. It
requests the current encoder again on the next operation. A process
per call discards the optimized graph. A graph per session multiplies
the memory cost. One slot means requests can queue, so queueing and any
restart count against end-to-end latency.

A maintenance turn executes one operation of the optimized inference graph
or one independent group of rows of a separable operation.
A search turn executes one complete search embedding. The next operation
of a repair keeps its own intermediate tensors and window accumulator.
A waiting search uses a fresh execution state over the same immutable
weights. It cannot start a second load. Unload before switching model revisions. A crash discards
the slot and any incomplete output. A retry acquires the slot again.
Only the external encoder can attest to a completed FP32 output. The
existing window, input and receipt rules still apply. An optimized
artifact must identify the same model and tokenizer revision. A change
of arithmetic that changes even one component is outside this contract.
A mapped artifact and a precompiled graph are candidates for measurement.
Neither format alone guarantees a resident memory bound.

```agda
{-# OPTIONS --safe #-}
module Mimir.SharedEncoder where

open import Mimir.Purpose
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤?_; _+_; z≤n; s≤s)
open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length; map; filterᵇ)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
import Mimir.ApplicationStore as S
import Mimir.Text
import Data.Empty

data Slot : Set where
  unloaded : Slot
  loaded : Model → Slot

data Step : Slot → Slot → Set where
  start : ∀ m → Step unloaded (loaded m)
  reuse : ∀ m → Step (loaded m) (loaded m)
  release : ∀ m → Step (loaded m) unloaded
  lost : ∀ slot → Step slot unloaded
  sleep : Step unloaded unloaded

instances : Slot → ℕ
instances unloaded = 0
instances (loaded _) = 1

single : ∀ slot → instances slot ≤ 1
single unloaded = z≤n
single (loaded _) = s≤s z≤n

sameRevision : ∀ {m n} → Step (loaded m) (loaded n) → m ≡ n
sameRevision (reuse _) = refl

-- Timeout and uninterrupted quiet time use the same monotonic clock.
settle : ℕ → ℕ → Slot → Slot
settle timeout quiet slot with timeout ≤? quiet
... | yes _ = unloaded
... | no _ = slot

expires : ∀ timeout quiet slot → timeout ≤ quiet → settle timeout quiet slot ≡ unloaded
expires timeout quiet slot le with timeout ≤? quiet
... | yes _ = refl
... | no later = Data.Empty.⊥-elim (later le)

-- A backend change cannot weaken equality to a tolerance or recall score.
record Encoding (model : Model) (input : Mimir.Text.Text) (reference : S.Vector) : Set where
  field
    observed : Receipt
    encoder : Receipt.model observed ≡ model
    source : Receipt.input observed ≡ input
    bits : Receipt.output observed ≡ reference
    valid : Compatible model reference
```

## Who goes first?

Two FIFO queues feed the same slot. The repair queue below contains
the remaining operations of the active job before any later job. At every successful scheduling
round take one waiting interactive job first, then at most one waiting
maintenance job. An empty queue consumes no work. Arrivals go to the
tail for the next round. Continuous search cannot prevent a repair,
and a backlog of ten thousand repairs cannot run ahead of an already
waiting query. One interactive job per round deliberately trades some
throughput for progress of stored knowledge. Failed service consumes
no position. Recovery continues from the durable queue as specified
in DispatchOrder. Neither a restart nor an upgrade creates a second
round running concurrently for the same user.

```agda
open import Mimir.DispatchOrder using (At; first; later; append)

front : ∀ {A : Set} → List A → List A
front [] = []
front (x ∷ _) = x ∷ []

rest : ∀ {A : Set} → List A → List A
rest [] = []
rest (_ ∷ xs) = xs

schedule : ∀ {A : Set} → List A → List A → List A
schedule queries repairs = front queries ++ front repairs

ahead : ∀ {A : Set} (x : A) xs repairs →
  schedule (x ∷ xs) repairs ≡ x ∷ front repairs
ahead x xs repairs = refl

maintenance : ∀ {A : Set} (q : A) qs r rs →
  schedule (q ∷ qs) (r ∷ rs) ≡ q ∷ r ∷ []
maintenance q qs r rs = refl

advance : ∀ {A : Set} {x : A} {n xs} (arrivals : List A) →
  At x (suc (suc n)) xs → At x (suc n) (rest xs ++ arrivals)
advance arrivals (later pos) = append arrivals pos

after : ∀ {A : Set} → ℕ → List A → (ℕ → List A) → List A
after zero xs incoming = xs
after (suc n) xs incoming =
  after n (rest xs ++ incoming zero) (λ i → incoming (suc i))

turn : ∀ {A : Set} {x : A} {xs} n incoming → At x (suc n) xs →
  front (after n xs incoming) ≡ x ∷ []
turn zero incoming first = refl
turn (suc n) incoming pos =
  turn n (λ i → incoming (suc i)) (advance (incoming zero) pos)
```

## Can a query interrupt a single window?

Suppose a repair has started a 512-token window and a query arrives
during matrix multiplication. Checking only between beliefs would wait
for every remaining window. Checking between windows would still wait
for every remaining layer of this one. Instead finish the current graph
operation, check the search queue before the next operation, run at most
one waiting search, and resume the saved repair. Running two graphs at
once would contend for memory. Restarting the interrupted window could
starve repairs and duplicate contributions to the final mean.

A ready search here means a complete request for the loaded revision.
A different model must wait for the current job to finish before replacing
its weights. A failed query supplies no vector and cannot modify the saved
state. A failed repair publishes no partial result. If the process dies,
the durable queue still owns that repair. These are operation bounds,
not a claim that an external matrix kernel finishes in a fixed time.

In the trace below a query is an observation, never a function on the
repair state. Each operation transforms that state exactly once. The state
includes all accumulated sums, counts and the current graph position.
The two projections prove that arbitrary arrivals cannot change the
ordered computation or postpone its completion. The earlier FIFO law
applies to the ready searches at these same boundaries.

```agda
open import Data.List using (length)
import Data.Nat.Properties

module Interleave {A S : Set} where
  data Event : Set where
    answer : A → Event
    compute : (S → S) → Event

  before : List A → List Event → List Event
  before [] tail = tail
  before (q ∷ _) tail = answer q ∷ tail

  trace : List (S → S) → List A → (ℕ → List A) → List Event
  trace [] qs arrivals = []
  trace (op ∷ ops) qs arrivals = before qs
    (compute op ∷ trace ops (rest qs ++ arrivals zero) (λ i → arrivals (suc i)))

  priority : ∀ op ops q qs arrivals →
    trace (op ∷ ops) (q ∷ qs) arrivals ≡
      answer q ∷ compute op ∷ trace ops (qs ++ arrivals zero) (λ i → arrivals (suc i))
  priority op ops q qs arrivals = refl

  -- Each event accounts for exactly one visible history frame.
  frames : List Event → List (List A)
  frames [] = []
  frames (answer q ∷ es) = (q ∷ []) ∷ frames es
  frames (compute _ ∷ es) = [] ∷ frames es

  operations : List Event → List (S → S)
  operations [] = []
  operations (answer _ ∷ es) = operations es
  operations (compute f ∷ es) = f ∷ operations es

  exact : ∀ ops qs arrivals → operations (trace ops qs arrivals) ≡ ops
  exact [] qs arrivals = refl
  exact (op ∷ ops) [] arrivals =
    cong (op ∷_) (exact ops (arrivals zero) (λ i → arrivals (suc i)))
  exact (op ∷ ops) (q ∷ qs) arrivals =
    cong (op ∷_) (exact ops (qs ++ arrivals zero) (λ i → arrivals (suc i)))

  finish : S → List (S → S) → S
  finish state [] = state
  finish state (op ∷ ops) = finish (op state) ops

  preservation : ∀ state ops qs arrivals →
    finish state (operations (trace ops qs arrivals)) ≡ finish state ops
  preservation state ops qs arrivals = cong (finish state) (exact ops qs arrivals)

  progress : ∀ ops qs arrivals →
    length (trace ops qs arrivals) ≤ length ops + length ops
  progress [] qs arrivals = z≤n
  progress (op ∷ ops) qs arrivals rewrite Data.Nat.Properties.+-suc (length ops) (length ops)
    with qs
  ... | [] = s≤s (Data.Nat.Properties.m≤n⇒m≤1+n
    (progress ops (arrivals zero) (λ i → arrivals (suc i))))
  ... | q ∷ more = s≤s (s≤s
    (progress ops (more ++ arrivals zero) (λ i → arrivals (suc i))))
```

## What if a single operation itself takes seconds?

Attention normalizes each row independently. Splitting a row would change
its denominator and the order of floating point operations. Splitting
between rows instead lets a waiting query run sooner. For example, two
groups of 128 whole rows of width 512 each need 65,536 components per
group. Use that component budget for groups of contiguous equal-width
rows, always keeping a whole row. Preserve the library's reduction axes,
row alignment and row order. Where the layout does not admit that split,
keep the operation intact. The last group can be shorter.

Here a row denotes the entire atomic input to a normalization. The same
external function acts on every row in either execution. The equality
holds for every partition, even when the final group is short. A group
is one computation in the preceding schedule. A partial tensor remains
private until all groups succeed.

```agda
open import Data.List using (map; concat)
open import Data.List.Properties using (map-++)
open import Relation.Binary.PropositionalEquality using (trans; sym)

wholeRows : ∀ {A B : Set} (normalize : A → B) (groups : List (List A)) →
  concat (map (map normalize) groups) ≡ map normalize (concat groups)
wholeRows normalize [] = refl
wholeRows normalize (g ∷ gs) = trans
  (cong (map normalize g ++_) (wholeRows normalize gs))
  (sym (map-++ normalize g (concat gs)))
```

## How much unfinished attention work may a search suspend?

The logical batch fixes the padded width before any scheduling decision.
Holding two full windows at once keeps both attention tensors alive
while the search needs scratch space. Shortening the padded width could
change the reference calculation. Instead divide a batch into consecutive
groups with at most 512 padded positions per invocation. For width 512
the next window waits. For width 128 up to four fit. Padding, masks,
owner identities and the sequence of additions to each sum stay fixed.

The head of each nonempty group consumes one width of the remaining
capacity. A window always fits initially. The same row independence law
above applies to whole padded windows because attention never combines
different members of the batch. This relies on the external model's
independence across batch elements. Verify that assumption against its
outputs before accepting a model change.

```agda
open import Data.Nat using (_*_; _∸_)
open import Data.Nat.Properties using (m+[n∸m]≡n; +-monoʳ-≤)

fit : ℕ → ℕ → ℕ → ℕ
fit width free zero = zero
fit width free (suc n) with width ≤? free
... | yes _ = suc (fit width (free ∸ width) n)
... | no _ = zero

fits : ∀ width free n → fit width free n * width ≤ free
fits width free zero = z≤n
fits width free (suc n) with width ≤? free
... | no _ = z≤n
... | yes le = Relation.Binary.PropositionalEquality.subst
  (width + fit width (free ∸ width) n * width ≤_)
  (m+[n∸m]≡n le) (+-monoʳ-≤ width (fits width (free ∸ width) n))

nonempty : ∀ {width} n → width ≤ 512 → 1 ≤ fit width 512 (suc n)
nonempty {width} n le with width ≤? 512
... | yes _ = s≤s z≤n
... | no reject = Data.Empty.⊥-elim (reject le)
```

## What counts as a warm request?

Measure the slot at admission, before starting any work for that call.
A retry belongs to that call. Loading a new model on a cold call cannot
turn it into a warm observation. A session upgrade may preserve an
already loaded matching revision. Changing revisions first retires the
old instance. The clock measures the uninterrupted quiet interval since
the previous service use. A maintenance command is also a use.

The serialized trace below is for the local encoder. The mathematical
reference supplies the vector for the exact model revision and input.
This is an external numerical observation, independent of the candidate
loader. It includes the window rule. Values in the Agda vector denote
the widened stored FP32 components. A failed call has no receipt and
cannot be classified as a successful inference. Background work is
charged in the process measurements even if there is no search.

For each uninterrupted maintenance interval the external evaluator supplies
the actual operator list, ready queue and arrivals. A frame records either
one query or one operation. The local history must agree with the generated
schedule throughout that interval. A failure ends the interval and is
accounted separately. Natural numbers here identify intermediate states,
without modelling the library’s tensor arithmetic.

```agda
import Mimir.RetrievalProtocol
Reference = Model → Mimir.Text.Text → S.Vector

data Work (ref : Reference) (m : Model) : Slot → Slot → List Search → Set where
  serve : ∀ {from a r} → Step from (loaded m) →
    Search.queryReceipt a ≡ just r →
    (e : Encoding m (Mimir.RetrievalProtocol.Request.query (Search.request a))
      (ref m (Mimir.RetrievalProtocol.Request.query (Search.request a)))) →
    Encoding.observed e ≡ r →
    Work ref m from (loaded m) (a ∷ [])
  skip : ∀ {from a} → Search.queryReceipt a ≡ nothing →
    Work ref m from from (a ∷ [])
  failed : ∀ {from a} → Search.queryReceipt a ≡ nothing →
    Work ref m from unloaded (a ∷ [])
  background : ∀ {from} → Step from (loaded m) → Work ref m from (loaded m) []
  stop : ∀ {from} → Work ref m from unloaded []
  quiet : ∀ {from} → Work ref m from from []

warm : Slot → Bool
warm unloaded = false
warm (loaded _) = true

module Replay = Interleave {Search} {ℕ}

record Interval : Set where
  field
    operators : List (ℕ → ℕ)
    ready : List Search
    incoming : ℕ → List Search
  events = Replay.trace operators ready incoming

observations : History → ℕ → ℕ → List (List Search)
observations h startAt zero = []
observations h startAt (suc n) =
  Frame.searches (h startAt) ∷ observations h (suc startAt) n

record RecordedOperation (starts : ℕ → Maybe Interval) (n : ℕ) : Set where
  field
    begin offset : ℕ
    interval : Interval
    op : ℕ → ℕ
    recorded : starts begin ≡ just interval
    time : n ≡ begin + offset
    computed : At (Replay.compute op) (suc offset) (Interval.events interval)

open import Data.Unit using (⊤)

account : ∀ {ref m from to calls} → (ℕ → Maybe Interval) → ℕ →
  Work ref m from to calls → Set
account starts n (background _) = RecordedOperation starts n
account starts n (serve _ _ _ _) = ⊤
account starts n (skip _) = ⊤
account starts n (failed _) = ⊤
account starts n stop = ⊤
account starts n quiet = ⊤

record Local (ref : Reference) (h : History) : Set where
  field
    timeout : ℕ
    slot : ℕ → Slot
    elapsedQuiet : ℕ → ℕ
    initial : slot 0 ≡ unloaded
  admission : ℕ → Slot
  admission n = settle timeout (elapsedQuiet n) (slot n)
  field
    maintenanceAt : ℕ → Maybe Interval
    scheduled : ∀ n interval → maintenanceAt n ≡ just interval →
      observations h n (length (Interval.events interval)) ≡
      Replay.frames (Interval.events interval)
    stored : ∀ n b (proof : Indexed (at h n) b) →
      Receipt.output (Indexed.evidence proof) ≡ ref (Snp.encoder (at h n)) (B.content b)
    rounds : ∀ n → Work ref (Snp.encoder (at h n)) (admission n) (slot (suc n))
      (Frame.searches (h n))
    accounted : ∀ n → account maintenanceAt n (rounds n)

  afterTimeout : ∀ n → timeout ≤ elapsedQuiet n → warm (admission n) ≡ false
  afterTimeout n le = cong warm (expires timeout (elapsedQuiet n) (slot n) le)

equalOutput : ∀ {ref m from to a r} → Work ref m from to (a ∷ []) →
  Search.queryReceipt a ≡ just r →
  Receipt.output r ≡ ref m (Mimir.RetrievalProtocol.Request.query (Search.request a))
equalOutput (serve _ seen e refl) eq with Relation.Binary.PropositionalEquality.trans
  (Relation.Binary.PropositionalEquality.sym seen) eq
... | refl = Encoding.bits e
equalOutput (skip nothingHere) eq with Relation.Binary.PropositionalEquality.trans
  (Relation.Binary.PropositionalEquality.sym nothingHere) eq
... | ()
equalOutput (failed nothingHere) eq with Relation.Binary.PropositionalEquality.trans
  (Relation.Binary.PropositionalEquality.sym nothingHere) eq
... | ()
```
