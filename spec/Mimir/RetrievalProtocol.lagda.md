# How Mimir finds relevant beliefs

`query_relevant` takes a context string and can also take a project, a belief
type preference, a result count, and a request for citations. It returns the
original context, ranked beliefs, and a report of whether semantic search ran.
The [MCP request decoder](PublicRequest.lagda.md) requires supplied counts to be
positive. The search only reads stored beliefs and their links.

## Report what was searched

Only a score for every eligible owner allows `performed`. A nonempty proper
subset gives `degraded`. No scored owner in a nonempty pool gives
`unavailable` with cause `missing_index`. Compare identities before ranking,
since returning five results says nothing about how many were scored.
The other outcomes are `not_needed` because there were no
eligible beliefs, and `unavailable` with a cause, explanation, and suggested
next action. An unavailable semantic search can still return useful lexical
and graph results. For example, a configured provider that returns a zero
vector produces `invalid_provider_reply` even when lexical matches are found.
A blank context produces `unsupported_content` when eligible beliefs exist.
A database read failure returns an error. The
[MCP report encoder](ApplicationOutput.lagda.md) defines the wire fields.

A project-scoped search for cache settings uses the caller’s
context and requested result count.

Returning every nearby match maximizes recall but makes the agent
filter the results itself.

A search can find useful text even when the embedding service is unavailable. Hiding
the loss of semantic matching would make that result hard to interpret. Failing
every such request would discard useful lexical matches. `Report` keeps the answer
and the semantic status together throughout expansion.

```agda
{-# OPTIONS --safe #-}
module Mimir.RetrievalProtocol where

open import Data.Bool using (Bool; true; false)
open import Data.Float.Base using (Float)
open import Data.List using (List; []; _∷_; _++_; map; filterᵇ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Mimir.UUIDGroups using (UUID)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤)
open import Data.String using (toList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Text using (Text; nonblank)
open import Mimir.DocumentQuery using (usableVector)
import Mimir.CandidateGraph as Graph
import Mimir.LearningCandidates as Candidates
import Mimir.RetrievalRanking as R

-- Semantic retrieval can be unavailable for this particular input. It is not
-- equivalent to a completed search with no matches, and must survive every
-- later lexical/graph/evidence step into the public response.
data UnavailableCause : Set where
  notConfigured unsupportedContent providerFailure invalidProviderReply missingIndex : UnavailableCause

record Unavailable : Set where
  constructor unavailable
  field
    cause : UnavailableCause
    reason nextAction : Text

data SemanticStatus : Set where
  performed partialIndex noEligibleBeliefs : SemanticStatus
  notAvailable : Unavailable → SemanticStatus

open import Mimir.UUIDGroups using (_≟UUID_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.DecPropositional _≟UUID_ using (_∈?_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Empty using (⊥-elim)

noScores : Unavailable
noScores = unavailable missingIndex
  (toList "No eligible belief has a current usable vector.")
  (toList "Check embedding service and repair progress.")

AllScored : List Graph.BeliefValues → List UUID → Set
AllScored bs scored = ∀ b → b ∈ bs → Graph.BeliefValues.identity b ∈ scored

checkScores : ∀ bs scored → Dec (AllScored bs scored)
checkScores [] scored = yes (λ b ())
checkScores (b ∷ bs) scored with Graph.BeliefValues.identity b ∈? scored
... | no absent = no (λ all → absent (all b (here refl)))
... | yes found with checkScores bs scored
...   | no gap = no (λ all → gap (λ c m → all c (there m)))
...   | yes rest = yes λ { _ (here refl) → found ; c (there m) → rest c m }

coverage : List Graph.BeliefValues → List UUID → SemanticStatus
coverage bs [] = notAvailable noScores
coverage bs is@(_ ∷ _) with checkScores bs is
... | yes _ = performed
... | no _ = partialIndex

performedCovers : ∀ bs is → coverage bs is ≡ performed → AllScored bs is
performedCovers bs [] ()
performedCovers bs is@(_ ∷ _) eq with checkScores bs is
... | yes proof = proof
... | no _ = ⊥-elim (impossible eq)
  where
  impossible : ¬ (partialIndex ≡ performed)
  impossible ()

scopedScores : List Graph.BeliefValues → List UUID → List UUID
scopedScores bs = filterᵇ (λ i → R.member i (map Graph.BeliefValues.identity bs))

record Report (A : Set) : Set where
  constructor report
  field
    context : Text
    beliefs : List A
    semanticSearch : SemanticStatus

EmbeddingReply = Unavailable ⊎ List (List Float)

record Request : Set where
  constructor request
  field query : Text; limit : Maybe ℕ; project : Maybe Text
        preference : Maybe Candidates.Memory; embeddingsEnabled : Bool

record Context : Set where
  constructor context
  field requestValue : Request; superseded : List UUID
        token vector : List UUID; matched pool : List Graph.BeliefValues
        semanticSearch : SemanticStatus

```

Read each constructor as the information needed to ask the next question. The
overlay supplies extra identities, the belief read determines eligibility, and only
a usable embedding can start a vector query.

A network call gives a writer time to replace a belief. Carrying the old
rows across that call can combine two versions in one answer. Holding
the read open instead blocks other work on this connection. The
`embedding` state therefore holds only the request. Both success and
failure enter `refreshOverlay` and then `refreshRows`. Recompute tokens
from that view even for lexical fallback. If the last candidate disappeared,
return no eligible beliefs. Neither refresh can start a second provider call. The point of failure matters.

| Observation | Next decision | Reason |
| --- | --- | --- |
| No eligible beliefs | Skip embedding | No vector can add an eligible hit. |
| Blank query or missing provider | Continue with semantic search unavailable | Other ranking signals can still apply. |
| Unusable provider reply | Keep the fallback and its reason | A bad vector cannot be compared. |
| Database error during vector search | Enter `failed` | The requested read did not complete. |

```agda
data State : Set where
  overlay : Request → State
  beliefs : Request → List UUID → State
  embedding : Request → State
  refreshOverlay : Request → EmbeddingReply → State
  refreshRows : Request → EmbeddingReply → List UUID → State
  vectorQuery : Request → List UUID → List Graph.BeliefValues → List UUID → List Float → State
  closure : Context → UUID → List UUID → State
  neighbors : Context → Text → UUID → List UUID → List UUID → List UUID → State
  finished : Report Graph.BeliefValues → State
  failed : Text → State

Reply : State → Set
Reply (overlay r) = Text ⊎ List UUID
Reply (beliefs r retired) = Text ⊎ List Graph.BeliefValues
Reply (refreshOverlay r reply) = Text ⊎ List UUID
Reply (refreshRows r reply retired) = Text ⊎ List Graph.BeliefValues
Reply (embedding r) = EmbeddingReply
Reply (vectorQuery r retired all token vector) = Text ⊎ List UUID
Reply (closure c id seeds) = Text ⊎ List (UUID × UUID)
Reply (neighbors c project id seeds frontier next) = Text ⊎ List Graph.BeliefValues
Reply (finished result) = ⊤
Reply (failed message) = ⊤
```

## Select eligible beliefs before semantic ranking

Working beliefs and beliefs superseded by a review are excluded. A project
search includes beliefs tagged with that project and untagged global beliefs.
The current set of superseded beliefs applies to both scoped and unscoped
searches.
For example, a working belief with the closest vector cannot take the first
semantic rank and change the scores of the returned beliefs.

The embedding provider supplies one finite, nonzero query vector.
PostgreSQL ranks eligible stored vectors with a cosine direction by increasing
cosine distance. Equal distances may arrive in either order. Stored vectors
must be compatible with the configured provider for a cosine comparison.
Mimir sends all eligible identities and leaves the requested result count for
the final ranking step. The contract relies on PostgreSQL for distance and
on the embedding provider for vector production.

```agda
data Command : Set where
  readActiveOverlay : Command
  listBeliefs : Maybe Text → Command
  embedQuery : Text → Command
  queryVector : List Float → List UUID → Command
  readPropagationLinks : Command
  readNeighbors : UUID → Text → Command

command : State → Maybe Command
command (overlay r) = just readActiveOverlay
command (beliefs r retired) = just (listBeliefs (Request.project r))
command (refreshOverlay r reply) = just readActiveOverlay
command (refreshRows r reply retired) = just (listBeliefs (Request.project r))
command (embedding r) = just (embedQuery (Request.query r))
command (vectorQuery r retired all token v) =
  just (queryVector v (map Graph.BeliefValues.identity all))
command (closure c id seeds) = just readPropagationLinks
command (neighbors c project id seeds frontier next) = just (readNeighbors id project)
command (finished result) = nothing
command (failed message) = nothing

unsupportedQuery : Unavailable
unsupportedQuery = unavailable unsupportedContent
  (toList "Semantic search is unavailable for a blank belief-search context.")
  (toList "Provide text describing the beliefs you want to find and resubmit.")

invalidVectorReply : Unavailable
invalidVectorReply = unavailable invalidProviderReply
  (toList "Semantic search requires one finite, nonzero vector for the query. The embedding provider did not return one.")
  (toList "These results use lexical and graph retrieval. Resolve the embedding provider response before requesting semantic search again.")

-- Keep first encountered row, preserving the service's append/visited order.
appendNew : List Graph.BeliefValues → List Graph.BeliefValues →
  List Graph.BeliefValues × List UUID
appendNew matched [] = matched , []
appendNew matched (b ∷ bs) with R.member (Graph.BeliefValues.identity b)
  (map Graph.BeliefValues.identity matched)
... | true = appendNew matched bs
... | false with appendNew (matched ++ (b ∷ [])) bs
...   | result , ids = result , (Graph.BeliefValues.identity b ∷ ids)
```

## Expand matches and rank the reply

Lexical search ignores case and counts the whitespace-separated query terms
that occur in the belief text. Lexical and semantic matches seed traversal
along support, cause, and defeat links. A project-scoped traversal stops at
ineligible neighbors. For example, a path through a belief in another project
cannot bring a later belief into scoped results. An unscoped traversal reads
the downstream closure and filters its returned beliefs. The search attaches
each candidate once.

The [ranking rules](RetrievalRanking.lagda.md) combine semantic and lexical
positions, the belief probability ranking, and the optional type preference.
The preference contributes to score and leaves other types eligible. The
count takes the prefix of that final ranking. With the same observations,
asking for one result therefore selects the first result of the unlimited
reply. Ties in the final score preserve candidate encounter order. Belief
UUIDs are used for identity and deduplication.

Database reads are observations made during the search. The ranking rule
applies to those observations. Concurrent writes can change the observations
on a later request. [Rust search](../../crates/core/src/lib.rs) assembles the
results and [the vector query](../../crates/core/src/store.rs) supplies the
cosine ordering.

## Why one graph read is enough for unscoped search

A request for one answer still needs the complete candidate order before
ranking. Suppose the token matches are A and B, A leads to D through a
working note, and B leads to C and D. The candidate order is A, B, D, C.
A single global sort could put C ahead of D and change the answer on a tie.
The working note connects the path but cannot appear in the reply. A
superseded belief behaves the same way here. Project search keeps its
stricter rule at each hop.

Keep the eligible rows already read for this request. If the seeds cover
them all, no graph result could add another eligible row. For example,
ten thousand vector matches covering ten thousand eligible beliefs require
zero traversal reads. Otherwise read the directed belief endpoints of
SUPPORTS, CAUSES and DEFEATS in one database statement. Contradictions and
document links cannot extend these paths. A failed read fails the request.

For each seed in encounter order, take its reachable IDs in ascending UUID
order, retaining the first occurrence of each eligible result. The model
allows one step per edge because a shortest path never needs to reuse an
edge. The starting node is already in the candidate list. The implementation
can mark a node expanded across seeds. Once a seed has exhausted its paths,
every continuation through its nodes has already been considered. Marking
all seeds expanded up front would be wrong because a later seed can be an
intermediate node of an earlier path.

Reading only the links for one seed at a time transfers less data on a
large disconnected graph. It also costs a transaction for each seed, even
when none have links. A shared list costs memory proportional to the links
and gives all seeds the same graph observation. A concurrent edit can change
the graph between the eligible row read and the link read. Only the earlier
eligible rows can enter this reply. The comparison with separate traversals
below assumes the same observed graph throughout.

```agda
module Batch where
  open import Data.List using (length; concatMap)
  open import Data.Nat using (zero; suc)
  open import Data.Product using (proj₁; proj₂)
  open import Mimir.UUIDGroups using (earlierID)
  open import Relation.Binary.PropositionalEquality using (trans)

  Links = List (UUID × UUID)

  Rows = List Graph.BeliefValues

  included : Rows → Rows → Bool
  included acc [] = true
  included acc (b ∷ bs) with R.member (Graph.BeliefValues.identity b)
    (map Graph.BeliefValues.identity acc)
  ... | true = included acc bs
  ... | false = false

  covered : Context → Bool
  covered c = included (Context.matched c) (Context.pool c)

  walk : ℕ → Links → List UUID → List UUID
  walk zero links ids = ids
  walk (suc n) links ids = walk n links (R.unique (ids ++
    map proj₂ (filterᵇ (λ e → R.member (proj₁ e) ids) links)))

  rows : Links → List Graph.BeliefValues → UUID → List Graph.BeliefValues
  rows links pool id = R.materialize
    (R.sort earlierID (walk (length links) links (id ∷ []))) pool

  merge : Rows → Rows → Rows
  merge acc [] = acc
  merge acc (b ∷ bs) with R.member (Graph.BeliefValues.identity b)
    (map Graph.BeliefValues.identity acc)
  ... | true = merge acc bs
  ... | false = merge (acc ++ (b ∷ [])) bs

  coveredRowsAddNothing : ∀ acc xs → included acc xs ≡ true → merge acc xs ≡ acc
  coveredRowsAddNothing acc [] proof = refl
  coveredRowsAddNothing acc (b ∷ bs) proof with R.member (Graph.BeliefValues.identity b)
    (map Graph.BeliefValues.identity acc)
  ... | true = coveredRowsAddNothing acc bs proof
  ... | false = impossible proof
    where
    impossible : ∀ {A : Set} → false ≡ true → A
    impossible ()

  separate : (UUID → Rows) → Rows → List UUID → Rows
  separate f acc [] = acc
  separate f acc (i ∷ is) = separate f (merge acc (f i)) is

  mergeAppend : ∀ acc xs ys → merge acc (xs ++ ys) ≡ merge (merge acc xs) ys
  mergeAppend acc [] ys = refl
  mergeAppend acc (b ∷ xs) ys with R.member (Graph.BeliefValues.identity b)
    (map Graph.BeliefValues.identity acc)
  ... | true = mergeAppend acc xs ys
  ... | false = mergeAppend (acc ++ (b ∷ [])) xs ys

  sameOrder : ∀ f acc ids → merge acc (concatMap f ids) ≡ separate f acc ids
  sameOrder f acc [] = refl
  sameOrder f acc (i ∷ is) = trans (mergeAppend acc (f i) (concatMap f is))
    (sameOrder f (merge acc (f i)) is)

  expand : Context → List UUID → Links → Rows
  expand c ids links = merge (Context.matched c) (concatMap (rows links (Context.pool c)) ids)
```

```agda
module Run (unicode : R.Unicode) where
  module F = R.Fusion

  finish : Context → State
  finish c = finished (report (Request.query r)
    (F.rank (Context.vector c) (Context.token c)
      (Request.preference r) (Request.limit r) (Context.matched c))
    (Context.semanticSearch c))
    where r = Context.requestValue c

```

Imagine fifty seeds with overlapping descendants. Asking for a whole unscoped
closure fifty times repeats much of the same work. The unscoped path can read the
links once and reuse them, skipping the read when the seeds already cover the
candidates. A project boundary changes the question. The scoped walk checks
eligibility at each hop so a hidden node cannot serve as a bridge between visible
nodes.

```agda
  seed : Context → List UUID → State
  seed c [] = finish c
  seed c (id ∷ seeds) with Request.project (Context.requestValue c)
  ... | just project = neighbors c project id seeds [] []
  ... | nothing with Batch.covered c
  ...   | true = finish c
  ...   | false = closure c id seeds

  seeded : Request → List UUID → List Graph.BeliefValues → List UUID → List UUID → SemanticStatus → State
  seeded r retired all token vector semantic = seed c (map Graph.BeliefValues.identity matched)
    where
    matched = R.materialize (R.unique (token ++ vector)) all
    c = context r retired token vector matched all semantic

  loaded : Request → List UUID → List Graph.BeliefValues → State
  loaded r retired [] = finished (report (Request.query r) [] noEligibleBeliefs)
  loaded r retired all@(_ ∷ _) with nonblank (Request.query r) | Request.embeddingsEnabled r
  ... | false | _ = seeded r retired all [] [] (notAvailable unsupportedQuery)
  ... | true | true = embedding r
  ... | true | false = seeded r retired all (R.tokenRanking unicode (Request.query r) all) []
    (notAvailable (unavailable notConfigured
      (toList "Semantic search was not performed because no embedding provider is configured.")
      (toList "These results use lexical and graph retrieval. Configure an embedding provider if semantic search is required.")))

  nextHop : Context → Text → List UUID → List UUID → List UUID → State
  nextHop c project seeds (id ∷ rest) next = neighbors c project id seeds rest next
  nextHop c project seeds [] (id ∷ next) = neighbors c project id seeds next []
  nextHop c project seeds [] [] = seed c seeds

  resume : Request → List UUID → List Graph.BeliefValues → List UUID → EmbeddingReply → State
  resume r retired all token (inj₁ why) = seeded r retired all token [] (notAvailable why)
  resume r retired all token (inj₂ (v ∷ [])) with usableVector v
  ... | true = vectorQuery r retired all token v
  ... | false = seeded r retired all token [] (notAvailable invalidVectorReply)
  resume r retired all token (inj₂ []) =
    seeded r retired all token [] (notAvailable invalidVectorReply)
  resume r retired all token (inj₂ (_ ∷ _ ∷ _)) =
    seeded r retired all token [] (notAvailable invalidVectorReply)

  refreshed : Request → List UUID → EmbeddingReply → List Graph.BeliefValues → State
  refreshed r retired reply [] = finished (report (Request.query r) [] noEligibleBeliefs)
  refreshed r retired reply all@(_ ∷ _) = resume r retired all (R.tokenRanking unicode (Request.query r) all) reply

  advance : (s : State) → Reply s → State
  advance (overlay r) (inj₁ error) = failed error
  advance (overlay r) (inj₂ retired) = beliefs r retired
  advance (beliefs r retired) (inj₁ error) = failed error
  advance (beliefs r retired) (inj₂ all) = loaded r retired
    (filterᵇ (R.eligible (Request.project r) retired) all)
  advance (embedding r) reply = refreshOverlay r reply
  advance (refreshOverlay r reply) (inj₁ error) = failed error
  advance (refreshOverlay r reply) (inj₂ retired) = refreshRows r reply retired
  advance (refreshRows r reply retired) (inj₁ error) = failed error
  advance (refreshRows r reply retired) (inj₂ all) = refreshed r retired reply
    (filterᵇ (R.eligible (Request.project r) retired) all)
  advance (vectorQuery r retired all token v) (inj₁ error) = failed error
  advance (vectorQuery r retired all token v) (inj₂ vector) =
    seeded r retired all token
      (scopedScores all vector) (coverage all (scopedScores all vector))
  advance (closure c id seeds) (inj₁ error) = failed error
  advance (closure c id seeds) (inj₂ links) =
    finish (record c { matched = Batch.expand c (id ∷ seeds) links })
  advance (neighbors c project id seeds frontier next) (inj₁ error) = failed error
  advance (neighbors c project id seeds frontier next) (inj₂ rows) with
    appendNew (Context.matched c) (filterᵇ (R.eligible (just project) (Context.superseded c)) rows)
  ... | matched , ids = nextHop (record c { matched = matched }) project seeds frontier (next ++ ids)
  advance s@(finished result) reply = s
  advance s@(failed error) reply = s

  -- Every graph reply ends unscoped traversal, regardless of seed count.
  noFurtherRead : ∀ c id seeds reply →
    command (advance (closure c id seeds) reply) ≡ nothing
  noFurtherRead c id seeds (inj₁ _) = refl
  noFurtherRead c id seeds (inj₂ _) = refl

  sameRankedReply : ∀ c id seeds links →
    advance (closure c id seeds) (inj₂ links) ≡
    finish (record c { matched = Batch.separate (Batch.rows links (Context.pool c))
      (Context.matched c) (id ∷ seeds) })
  sameRankedReply c id seeds links =
    Relation.Binary.PropositionalEquality.cong (λ xs → finish (record c { matched = xs }))
      (Batch.sameOrder (Batch.rows links (Context.pool c)) (Context.matched c) (id ∷ seeds))

  vectorFailureIsFailure : ∀ r retired all token v error →
    advance (vectorQuery r retired all token v) (inj₁ error) ≡ failed error
  vectorFailureIsFailure r retired all token v error = refl
```

## Preserve the availability report throughout traversal

Once the search has determined semantic availability, later graph reads
carry that status through to any completed reply. The theorem below applies
to every sequence of replies that reaches completion, including traversal
with repeated encounters. [ApplicationProtocol](ApplicationProtocol.lagda.md)
assembles this search with the optional [evidence read](EvidenceRead.lagda.md).

```agda
  -- Once semantic availability is known, further graph traversal must not
  -- erase it. Database failures remain failures, not fabricated empty hits.
  data Retains : SemanticStatus → State → Set where
    atClosure : ∀ c id seeds → Retains (Context.semanticSearch c) (closure c id seeds)
    atNeighbors : ∀ c project id seeds frontier next →
      Retains (Context.semanticSearch c) (neighbors c project id seeds frontier next)
    atFinished : ∀ result → Retains (Report.semanticSearch result) (finished result)
    atFailure : ∀ status error → Retains status (failed error)

  seedRetains : ∀ c ids → Retains (Context.semanticSearch c) (seed c ids)
  seedRetains c [] = atFinished _
  seedRetains c (id ∷ seeds) with Request.project (Context.requestValue c)
  ... | just project = atNeighbors c project id seeds [] []
  ... | nothing with Batch.covered c
  ...   | true = atFinished _
  ...   | false = atClosure c id seeds

  nextHopRetains : ∀ c project seeds frontier next →
    Retains (Context.semanticSearch c) (nextHop c project seeds frontier next)
  nextHopRetains c project seeds (id ∷ rest) next = atNeighbors c project id seeds rest next
  nextHopRetains c project seeds [] (id ∷ next) = atNeighbors c project id seeds next []
  nextHopRetains c project seeds [] [] = seedRetains c seeds

  advanceRetains : ∀ {status state} (reply : Reply state) → Retains status state →
    Retains status (advance state reply)
  advanceRetains (inj₁ error) (atClosure c id seeds) = atFailure _ error
  advanceRetains (inj₂ links) (atClosure c id seeds) = atFinished _
  advanceRetains (inj₁ error) (atNeighbors c project id seeds frontier next) = atFailure _ error
  advanceRetains (inj₂ rows) (atNeighbors c project id seeds frontier next)
    with appendNew (Context.matched c) (filterᵇ (R.eligible (just project) (Context.superseded c)) rows)
  ... | matched , ids = nextHopRetains (record c { matched = matched }) project seeds frontier (next ++ ids)
  advanceRetains reply (atFinished result) = atFinished result
  advanceRetains reply (atFailure status error) = atFailure status error

  data Returns : State → Report Graph.BeliefValues → Set where
    returned : ∀ result → Returns (finished result) result
    stepped : ∀ state (reply : Reply state) {result} →
      Returns (advance state reply) result → Returns state result

```

The last result must carry the status established during seeding, even when graph
expansion adds many hits. This statement concerns what survives the walk. The
ordering argument for batching and the cost of executing a particular database plan
are separate questions.

```agda
  completedRetainsStatus : ∀ {status state result} → Retains status state → Returns state result →
    Report.semanticSearch result ≡ status
  completedRetainsStatus (atFinished result) (returned .result) = refl
  completedRetainsStatus retained (stepped state reply rest) =
    completedRetainsStatus (advanceRetains reply retained) rest

```
