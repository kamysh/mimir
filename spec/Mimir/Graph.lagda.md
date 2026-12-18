# What survives addition or removal of a belief?

Distinguish reachability from a direct link. If A supports B and B supports C, C
may depend on A even though the user never entered an edge between them.

Adding a belief leaves unrelated nodes in place.

Rebuilding the whole graph from the new item would discard
existing knowledge.

Suppose A supports B and B contradicts C. Changing A gives a reason to revisit B.
Extending the same calculation to C would silently give a statement of
incompatibility the force of evidence. Mimir records the contradiction in both
directions with the same weight so a reader starting at either end can discover it.

```agda
{-# OPTIONS --safe #-}
module Mimir.Graph where

open import Mimir.Types
open import Mimir.UUIDGroups using (_≟UUID_)
open import Data.Bool            using (Bool; true; false; _∧_; _∨_; not)
open import Data.Nat             using (ℕ; _≤_; z≤n; s≤s; _≤ᵇ_)
open import Data.Nat.Properties  using (≤-refl; ≤-trans; ≤-total; ≤ᵇ-reflects-≤)
open import Data.String          using (String; _≟_)
open import Data.Maybe           using (Maybe; just; nothing)
open import Data.List            using (List; _∷_; []; length; take)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using () renaming (here to any-here)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
open import Relation.Nullary     using (does; ¬_; Reflects; ofʸ; ofⁿ)
open import Data.Sum             using (_⊎_; inj₁; inj₂)
open import Data.Empty           using (⊥-elim)

-- ---------------------------------------------------------------------------
-- MCP interface notes for Pattern and Belief operations
-- ---------------------------------------------------------------------------
-- Note: `MimirService::get_pattern` (store.rs) is an internal existence-check
-- used by `delete_pattern` before deletion.  It is NOT an MCP tool.  External
-- callers retrieve patterns only via `list_patterns`.
-- By contrast, `MimirService::get_belief` IS a public MCP tool (`get_belief`),
-- allowing callers to fetch a single belief by ID.
--
-- RETURN VALUE ASYMMETRY:
-- • get_belief: returns null JSON (Option<Belief> = None) for missing IDs —
--   not an error.  Callers must distinguish null from a belief object.
-- • delete_belief, delete_pattern: return {"deleted": false} for missing
--   IDs — also not errors.
-- • update_confidence, update_belief_probability, add_edge:
--   bail!() for missing IDs — these are error responses.
-- The distinction reflects whether the operation is a read-or-absent (get,
-- delete) vs a write that requires the target to exist (update, edge insert).
--
-- MCP SUCCESS RETURN FORMATS:
-- • insert_belief, insert_pattern: returns the full serialised Belief/Pattern
--   JSON object (all fields including id, timestamps, etc.).
-- • list_beliefs, list_patterns: returns a JSON array of serialised
--   Belief/Pattern objects.
-- • record_support, record_defeat, record_contradiction:
--   returns {"ok": true} on success (no belief data echoed).
-- • update_confidence: returns {"ok": true} on success.
-- • get_contradictions: returns a JSON array of [uuid_a, uuid_b] pairs.
--   Each active contradiction appears as two entries (a,b) and (b,a) due to
--   bidirectional storage (see BEHAVIORAL CONSEQUENCE note below).

-- ---------------------------------------------------------------------------
-- DETACH DELETE cascade invariant
-- Both delete_belief and delete_project use Cypher DETACH DELETE, which
-- removes the matched vertex AND all edges incident to it (in both directions,
-- all edge labels).  There is no need for a separate edge-cleanup step.
--
-- Behavioral consequences:
-- • After delete_belief(A), any prior SUPPORTS/DEFEATS/CAUSES/CONTRADICTS
--   edges touching A are gone from the graph.
-- • get_downstream_beliefs from a node that supported A will no longer reach A.
-- • get_contradiction_pairs will no longer list A.
-- • get_edges_among on a set that included A's ID will return no edges
--   referencing A.
-- • addEdgePrecondition from A _ beliefs = false (A is not in beliefs).
--
-- delete_belief  returns {deleted: true/false} — false if ID unknown (not error).
-- delete_pattern  returns {deleted: true/false} — same shape as delete_belief.
-- delete_project  returns {deleted: count}      — count of beliefs + patterns removed (0 if none).
-- The {deleted: bool} shape is the same for belief and pattern; the {deleted: N}
-- (integer) shape is used only for the bulk delete_project operation.
-- ---------------------------------------------------------------------------

-- ---------------------------------------------------------------------------
-- delete_project
-- Beliefs tagged with a project can be bulk-deleted when that project closes.
-- Modelled as a filter over a flat list of beliefs.
-- ---------------------------------------------------------------------------

matchesProject : String → Belief → Bool
matchesProject proj b with Belief.project b
... | nothing = false
... | just p  = does (p ≟ proj)

deleteProject : String → List Belief → List Belief
deleteProject proj []       = []
deleteProject proj (b ∷ bs) with not (matchesProject proj b)
... | true  = b ∷ deleteProject proj bs
... | false = deleteProject proj bs

-- deleteProject never increases the list length:
private
  n≤suc-n : ∀ n → n ≤ Data.Nat.suc n
  n≤suc-n Data.Nat.zero    = z≤n
  n≤suc-n (Data.Nat.suc m) = s≤s (n≤suc-n m)

deleteProject-smaller :
  ∀ (proj : String) (beliefs : List Belief) →
  length (deleteProject proj beliefs) ≤ length beliefs
deleteProject-smaller proj []       = z≤n
deleteProject-smaller proj (b ∷ bs) with not (matchesProject proj b)
... | true  = s≤s (deleteProject-smaller proj bs)
... | false = ≤-trans (deleteProject-smaller proj bs) (n≤suc-n (length bs))

-- ---------------------------------------------------------------------------
-- delete_project — Pattern extension
-- Patterns tagged with a project are also bulk-deleted by delete_project.
-- Modelled as a filter over a flat list of patterns, symmetric with beliefs.
-- ---------------------------------------------------------------------------

matchesPatternProject : String → Pattern → Bool
matchesPatternProject proj p with Pattern.project p
... | nothing = false
... | just q  = does (q ≟ proj)

deleteProjectPatterns : String → List Pattern → List Pattern
deleteProjectPatterns proj []       = []
deleteProjectPatterns proj (p ∷ ps) with not (matchesPatternProject proj p)
... | true  = p ∷ deleteProjectPatterns proj ps
... | false = deleteProjectPatterns proj ps

deleteProjectPatterns-smaller :
  ∀ (proj : String) (patterns : List Pattern) →
  length (deleteProjectPatterns proj patterns) ≤ length patterns
deleteProjectPatterns-smaller proj []       = z≤n
deleteProjectPatterns-smaller proj (p ∷ ps) with not (matchesPatternProject proj p)
... | true  = s≤s (deleteProjectPatterns-smaller proj ps)
... | false = ≤-trans (deleteProjectPatterns-smaller proj ps) (n≤suc-n (length ps))

-- ---------------------------------------------------------------------------
-- CONTRADICTS edge bidirectionality
-- The CONTRADICTS relation is stored as TWO directed edges (a→b and b→a).
-- This ensures that get_contradiction_pairs() discovers both directions, and
-- that the logical symmetry proved in isContradicting-sym is reflected in the
-- physical graph structure, not just in the comparison function.
--
-- Rust (store.rs insert_contradicts):
--   CREATE (a)-[r1:CONTRADICTS {weight: w}]->(b)
--   CREATE (b)-[r2:CONTRADICTS {weight: w}]->(a)
--
-- The model below captures the invariant: both directed edges exist with the
-- same weight after a bidirectional insert.
-- ---------------------------------------------------------------------------

record ContradictEdge : Set where
  constructor mkContradicts
  field
    fromId : NodeId
    toId   : NodeId
    weight : Prob

-- Bidirectional insert produces the symmetric pair.
contradictsBidirectional :
  ∀ (a b : NodeId) (w : Prob) →
  ContradictEdge.fromId (mkContradicts a b w) ≡
    ContradictEdge.toId (mkContradicts b a w)
contradictsBidirectional a b w = refl

-- Weight is the same in both directions.
contradictsSameWeight :
  ∀ (a b : NodeId) (w : Prob) →
  ContradictEdge.weight (mkContradicts a b w) ≡
    ContradictEdge.weight (mkContradicts b a w)
contradictsSameWeight a b w = refl

-- BEHAVIORAL CONSEQUENCE: get_contradiction_pairs() returns BOTH (a,b) and
-- (b,a) for every inserted contradiction, because two directed edges are
-- stored.  detect_active_contradictions iterates this list without
-- deduplication.  Therefore get_contradictions() returns BOTH (a,b) and
-- (b,a) whenever P(a)+P(b)>1.0 — each active pair appears twice with
-- swapped IDs.  This is consistent with isContradicting-sym: both orderings
-- are equally valid reports of the same logical conflict.  Callers of the
-- `get_contradictions` MCP tool should expect symmetric duplicate pairs.

-- record_contradiction MCP tool: the `weight` parameter is optional.
-- When omitted, the Rust dispatcher defaults to 1.0 (full contradiction).
-- In percent-integer terms: 100 ↔ 1.0 in f64.
contradictionWeightDefault : Prob
contradictionWeightDefault = mkProb 100

-- ---------------------------------------------------------------------------
-- Weight parameter optionality across MCP edge-insertion tools
-- record_support:       weight is REQUIRED  — dispatch uses ok_or_else;
--                       absent weight is a JSON-RPC error response.
-- record_defeat:        weight is REQUIRED  — same pattern.
-- record_contradiction: weight is OPTIONAL  — dispatch uses unwrap_or(1.0);
--                       absent weight silently defaults to full conflict.
-- record_cause:         weight is REQUIRED  — dispatch uses ok_or_else, same
--                       pattern as record_support/record_defeat.
-- ---------------------------------------------------------------------------

edgeWeightRequired : EdgeLabel → Bool
edgeWeightRequired SUPPORTS    = true
edgeWeightRequired DEFEATS     = true
edgeWeightRequired CAUSES      = true   -- record_cause MCP tool; weight required
edgeWeightRequired CONTRADICTS = false  -- optional MCP param, defaults to 1.0

data RequiredWeight : EdgeLabel → Set where
  supportWeight : RequiredWeight SUPPORTS
  defeatWeight : RequiredWeight DEFEATS
  causeWeight : RequiredWeight CAUSES

edgeWeightRequiredSound : ∀ label → edgeWeightRequired label ≡ true → RequiredWeight label
edgeWeightRequiredSound SUPPORTS required = supportWeight
edgeWeightRequiredSound DEFEATS required = defeatWeight
edgeWeightRequiredSound CAUSES required = causeWeight

edgeWeightRequiredComplete : ∀ label → RequiredWeight label → edgeWeightRequired label ≡ true
edgeWeightRequiredComplete label supportWeight = refl
edgeWeightRequiredComplete label defeatWeight = refl
edgeWeightRequiredComplete label causeWeight = refl

-- ---------------------------------------------------------------------------
-- Defeat edge insertion triggers automatic propagation.
-- In lib.rs (MimirService::add_edge):
--   if edge_type == EdgeType::Defeats { self.propagate_from(from_id).await? }
-- No such auto-trigger occurs for SUPPORTS, CAUSES, or CONTRADICTS edges.
--
-- TRAVERSAL CAVEAT: propagate_from determines the subgraph via
-- get_downstream_beliefs, which follows ONLY SUPPORTS/CAUSES edges (Cypher
-- [:SUPPORTS*1..10] UNION [:CAUSES*1..10]).  DEFEATS edges are not traversed.
-- Consequence: if you add A →DEFEATS→ B and B is NOT also reachable from A
-- via SUPPORTS/CAUSES, then B is absent from `downstream`, absent from `ids`,
-- and absent from `get_edges_among(&ids)`.  B's probability is NOT updated.
-- The defeat effect on B is realised only when B is reachable from A via
-- SUPPORTS/CAUSES AND a DEFEATS edge to B exists within that subgraph.
--
-- MANUAL INVOCATION: `propagate_from` is ALSO a public MCP tool.  Callers
-- can invoke it manually with any seed belief ID to re-run defeat propagation
-- without inserting a new edge.  The auto-trigger on DEFEATS insertion and
-- the manual MCP tool call the same underlying MimirService::propagate_from.
-- ---------------------------------------------------------------------------

-- Whether inserting an edge of this label auto-triggers propagate_from.
-- Reuses the EdgeLabel type defined above.
autoPropagate : EdgeLabel → Bool
autoPropagate DEFEATS = true
autoPropagate _       = false

autoPropagate-only-defeats :
  ∀ (e : EdgeLabel) →
  autoPropagate e ≡ true →
  e ≡ DEFEATS
autoPropagate-only-defeats DEFEATS     refl = refl
autoPropagate-only-defeats SUPPORTS    ()
autoPropagate-only-defeats CAUSES      ()
autoPropagate-only-defeats CONTRADICTS ()

-- propagate_from MCP RETURN FORMAT:
-- The MCP tool returns a JSON array of objects, one per affected downstream
-- belief: [{"id": "<uuid>", "new_probability": <f64>}, ...].
-- The list contains only beliefs whose probability was recomputed during the
-- BFS — beliefs not reachable via SUPPORTS/CAUSES from the seed, or the seed
-- itself, are absent.  An empty array means no downstream beliefs exist.
-- (The service returns Vec<(Uuid, Probability)>; the MCP layer serializes
-- each pair as {id: uid.to_string(), new_probability: prob.value()}.)

-- ---------------------------------------------------------------------------
-- add_edge endpoint-existence precondition
-- insert_edge uses `MATCH (a:Belief {id:from}), (b:Belief {id:to}) CREATE ...`.
-- insert_contradicts uses the same pattern.  If either belief does not exist
-- the MATCH returns empty rows and the store bails!() with an error.
-- The service layer (lib.rs::add_edge) does NOT pre-check — the bail!()
-- propagates as anyhow::Error to the caller.  Applies to all four edge labels.
-- Consequence: unlike `insert_belief` (which always creates), add_edge is
-- partial — it only succeeds when both endpoints already exist.
-- ---------------------------------------------------------------------------

-- Boolean equality for opaque node identifiers.
_nodeEq_ : NodeId → NodeId → Bool
_nodeEq_ (mkNodeId m) (mkNodeId n) = does (m ≟UUID n)

-- Is a NodeId present in a flat list of Beliefs?
beliefListContains : NodeId → List Belief → Bool
beliefListContains _  []       = false
beliefListContains x  (b ∷ bs) = (x nodeEq Belief.id b) ∨ beliefListContains x bs

-- Precondition satisfied iff both endpoints are present in the belief store.
addEdgePrecondition : NodeId → NodeId → List Belief → Bool
addEdgePrecondition from to beliefs =
  beliefListContains from beliefs ∧ beliefListContains to beliefs

-- If the store is empty, the precondition always fails.
addEdgePrecondition-empty-false :
  ∀ (from to : NodeId) →
  addEdgePrecondition from to [] ≡ false
addEdgePrecondition-empty-false _ _ = refl

-- ---------------------------------------------------------------------------
-- Structural insertion of an already prepared belief. Public insertion must
-- prepare its embedding and validate an indexed supporting passage before
-- atomic publication. Similarity alone does not authorize a source attachment
-- or a probability change.
-- ---------------------------------------------------------------------------

insertBelief : Belief → List Belief → List Belief
insertBelief b beliefs = b ∷ beliefs

insertBelief-length :
  ∀ (b : Belief) (beliefs : List Belief) →
  length (insertBelief b beliefs) ≡ Data.Nat.suc (length beliefs)
insertBelief-length _ _ = refl

-- ---------------------------------------------------------------------------
-- PROPAGATION SCOPE (Phase 3 revision).
--
-- The propagation graph is the set of edge labels that carry evidence between
-- beliefs: SUPPORTS, CAUSES, and DEFEATS.  CONTRADICTS is NOT a propagation
-- edge (it is detected, never propagated — Mimir.Inference skips it).
--
-- A propagation from a seed recomputes the COMPLETE transitive closure of the
-- seed under propagation edges — UNBOUNDED (no depth cap) — and traversing
-- DEFEATS as well as SUPPORTS/CAUSES.  This replaces the old design where
-- get_downstream_beliefs followed only [:SUPPORTS*1..10] ∪ [:CAUSES*1..10]:
--   • DEFEATS was not traversed, so S →DEFEATS→ T left T's posterior UNCHANGED
--     unless T was independently SUPPORTS/CAUSES-reachable (the defeat was inert
--     for the most common case);
--   • the 10-hop cap excluded deep descendants, which — once propagation
--     re-derives a node from its complete incoming edges — would be read as
--     stale "external" parents.
-- Recomputing the full closure under all three labels fixes both: every node
-- whose posterior the seed can affect is in the recompute set, so the only
-- genuine "external" parent of an in-set node is one NOT reachable from the
-- seed at all (its mean truly does not move this propagation).
--
-- propagate_from SEED-EXISTENCE PRECONDITION (lib.rs):
--   The service first calls `get_belief(seed_id)` and bails!() if None.
-- ---------------------------------------------------------------------------

-- Which edge labels define the propagation graph.
propagates : EdgeLabel → Bool
propagates SUPPORTS    = true
propagates CAUSES      = true
propagates DEFEATS     = true
propagates CONTRADICTS = false

-- The propagation labels are exactly the three labels with required weights.
-- These laws cover every label, including rejection of CONTRADICTS.
propagatesSound : ∀ label → propagates label ≡ true → RequiredWeight label
propagatesSound SUPPORTS propagated = supportWeight
propagatesSound DEFEATS propagated = defeatWeight
propagatesSound CAUSES propagated = causeWeight

propagatesComplete : ∀ label → RequiredWeight label → propagates label ≡ true
propagatesComplete label supportWeight = refl
propagatesComplete label defeatWeight = refl
propagatesComplete label causeWeight = refl

-- A directed propagation edge between two beliefs (label restricted to a
-- propagation label by `propagates`).
```

Two decisions govern the timing and extent of work. `autoPropagate` singles out a
defeat for immediate processing. Once processing has begun, `Reaches` admits a
longer chain through support, cause and defeat. Starting a calculation for every
inserted link would buy immediate updates at the cost of repeated walks. Using the
start condition to filter the walk itself would lose legitimate downstream changes.

```agda
record PropEdge : Set where
  constructor mkPropEdge
  field
    src    : NodeId
    dst    : NodeId
    plabel : EdgeLabel

open PropEdge

-- Reachability of a node from a seed via propagation edges — the UNBOUNDED
-- transitive closure (no depth limit). `Reaches g seed n` means n is the seed
-- itself or is the dst of a propagation edge whose src is already reached.
data Reaches (g : List PropEdge) (seed : NodeId) : NodeId → Set where
  here  : Reaches g seed seed
  step  : ∀ {to} (e : PropEdge)
        → e ∈ g                       -- the edge is in the graph
        → dst e ≡ to
        → propagates (plabel e) ≡ true
        → Reaches g seed (src e)      -- src already reached
        → Reaches g seed to           -- ⇒ dst reached

-- CLOSURE (the core requirement): if a node is reached and a propagation edge
-- leaves it, the edge's target is also reached — for EVERY propagation label,
-- DEFEATS included.  So the recompute set is closed; no affected node is left
-- out of the recompute set.
reaches-closed :
  ∀ (g : List PropEdge) (seed : NodeId) (e : PropEdge)
  → e ∈ g
  → propagates (plabel e) ≡ true
  → Reaches g seed (src e)
  → Reaches g seed (dst e)
reaches-closed g seed e mem pl r = step e mem refl pl r

-- Every defeat edge from a reached source reaches its target in any graph.
defeat-target-is-reached :
  ∀ (g : List PropEdge) (seed s t : NodeId) →
  mkPropEdge s t DEFEATS ∈ g → Reaches g seed s → Reaches g seed t
defeat-target-is-reached g seed s t member source =
  reaches-closed g seed (mkPropEdge s t DEFEATS) member
    (propagatesComplete DEFEATS defeatWeight) source

-- ---------------------------------------------------------------------------
-- PHASE 3 — RETIRED SCALAR SETTERS.
-- Under Phase 3 (Mimir.Beta), a belief's evidence state is the Beta pair (α,β),
-- and probability = mean = α/(α+β), confidence = strength-derived, are CACHED
-- views recomputed from (α,β) on load — NOT independently writable scalars.
-- The legacy field-independent setters `update_belief_probability` and
-- `update_belief_confidence` are therefore RETIRED: belief evidence state is
-- written ONLY via the Beta posterior (store update_belief_beta, governed by
-- Mimir.Beta.store-load-round-trip).  The two former lemmas that modelled the
-- scalar setters as independent field writes —
--   • propagate-updates-probability-not-confidence  (update_belief_probability
--     touched probability only), and
--   • update-confidence-preserves-probability        (update_confidence left
--     probability intact)
-- — described an operation that no longer exists and are removed.  Their truth
-- was trivial field independence; nothing downstream depended on them.
-- ---------------------------------------------------------------------------

-- ---------------------------------------------------------------------------
-- SEED IS CLAMPED (Phase 3 invariant — the seed is the propagation's INPUT).
--
-- A propagation re-derives every node DOWNSTREAM of the seed, but the seed
-- itself is HELD at its input mean and never recomputed — even if edges point
-- INTO it (a cycle A→S, S→A).  The seed is the fixed point that drives the
-- change; recomputing it would make the input depend on the output.  This is
-- the deliberate design (chosen 2026-06-12): propagate_from(seed) answers
-- "given the seed at this value, what do its descendants become?".
--
-- Mechanically (inference.rs propagate_core): the seed has no entry in the
-- working `state`/`order`; mean_of(seed) returns the clamped `seed_prob`
-- unconditionally, and the seed is excluded from the `updated` set, so it is
-- never passed to update_belief_beta.  Modelled by a clamp function whose value
-- at the seed is the seed's own mean regardless of any incoming evidence.
-- ---------------------------------------------------------------------------

-- The mean a propagation assigns to the seed: its own input value, full stop.
seedClampedMean : Prob → Prob
seedClampedMean seedMean = seedMean

-- The clamp ignores any incoming evidence: for ANY evidence the seed might
-- receive, its reported mean is still its input mean.
seed-clamped :
  ∀ (seedMean : Prob) (incomingEvidence : Prob) →
  seedClampedMean seedMean ≡ seedMean
seed-clamped seedMean _ = refl

-- ---------------------------------------------------------------------------
-- CAUSES edges in the MCP interface
-- CAUSES participates in BFS propagation (boost_by_support, same as SUPPORTS),
-- in graph-expansion queries (get_downstream_beliefs follows CAUSES edges up to
-- depth 10), and is the ONLY label query_intervention traverses (do-operator).
-- The MCP layer exposes one record tool per edge label:
--   record_support       → SUPPORTS
--   record_cause         → CAUSES      (no auto-propagate; traversed by do(...))
--   record_defeat        → DEFEATS     (+ auto-propagate)
--   record_contradiction → CONTRADICTS (bidirectional)
-- All four dispatch to MimirService::add_edge; only DEFEATS triggers
-- propagate_from (autoPropagate above).
-- ---------------------------------------------------------------------------

-- ---------------------------------------------------------------------------
-- update_confidence / update_belief_probability — RETIRED (Phase 3).
-- See the "RETIRED SCALAR SETTERS" note above: belief evidence state is written
-- only via the Beta posterior (update_belief_beta).  The former field-
-- independence lemma `update-confidence-preserves-probability` is removed with
-- the operation it modelled.
-- ---------------------------------------------------------------------------

-- ---------------------------------------------------------------------------
-- query_relevant — hybrid retrieval invariants
-- Rust (MimirService::query_relevant):
--   0. Project scope (optional 3rd argument `project : Option<&str>`): when
--      given, EVERY leg below (candidate selection, graph expansion, and the
--      probability-prior list) is restricted to beliefs whose `project` field
--      equals the given value OR is unset — i.e. untagged/global beliefs stay
--      visible from any project's scope, but another project's tagged beliefs
--      do not. `project = None` (the default) is fully unscoped, identical to
--      pre-scoping behaviour. This applies uniformly to `list_beliefs` and
--      `get_contradictions` as well (both gained the same optional argument).
--   1. Candidate selection (HYBRID): the deduplicated UNION of
--        (a) token/keyword matches — beliefs whose lowercased content contains
--            at least one whitespace-split query term, and
--        (b) vector matches — cosine top-k over public.belief_embeddings
--            restricted to the in-scope id set when project scoping is active,
--            when an embedding backend is configured,
--      forms the seed set (membership only; final order is decided in step 3).
--      With no embedding backend, (b) is empty and selection degrades to the
--      token half. (This REPLACES the old whole-query substring match, which
--      required the entire query string to appear verbatim inside one belief —
--      so any multi-word natural-language query returned nothing.)
--   2. Graph expansion: SUPPORTS/CAUSES reachable beliefs added, filtered to
--      the in-scope id set (endpoint-only: a traversal that leaves scope and
--      re-enters it is not re-filtered mid-path).
--   3. Final order: WEIGHTED Reciprocal Rank Fusion (RRF, k=60) over THREE
--      ranked lists — vector (semantic, weight 1.0), token (lexical, weight
--      0.3), and a probability-PRIOR list (candidates by probability desc,
--      weight 0.1). Each list contributes weight/(k+rank); the per-belief
--      contributions sum and beliefs are sorted by that fused score descending.
--      The semantic leg leads (it is the reliable relevance signal); probability
--      enters as a weighted prior signal — NOT as a multiplier on the rank score
--      (the old `rrf_score × probability`, which let an irrelevant-but-confident
--      belief bury a strong semantic match).
--   4. Result selection is optional. An explicit count must be positive;
--      omission selects every match. Zero is an invalid supplied count.
--
-- This legacy section proves structural list properties. Current floating
-- RRF (including type preference), project/global selection and complete
-- retrieval transitions are defined in RetrievalRanking, RetrievalProtocol
-- and ApplicationProtocol. Cosine is a standard pgvector dependency operation;
-- its application filtering, ordering and LIMIT contract is explicit there.
--
-- MCP INTERFACE NOTE: the MCP tool input parameter is named "context" (not
-- "query") — the dispatch maps args["context"] to the service's `query: &str`.
-- The service method is MimirService::query_relevant(query, limit, project).
-- The parameter rename exists only at the MCP layer; internally it is "query".
--
-- Key invariants:
--   a. Current results use RetrievalRanking's weighted-RRF ordering. The
--      `IsSortedByProb` / `sort-by-prob-sorted` infrastructure below remains a
--      separate general utility, not the current retrieval implementation.
--   b. Explicit positive selection bounds the returned list (take-length).
-- ---------------------------------------------------------------------------

-- Limit bound: take n never produces more than n elements.
take-length : ∀ (n : ℕ) {A : Set} (xs : List A) → length (take n xs) ≤ n
take-length Data.Nat.zero    xs       = z≤n
take-length (Data.Nat.suc n) []       = z≤n
take-length (Data.Nat.suc n) (x ∷ xs) = s≤s (take-length n xs)

-- Caller-selected positive counts are applied after ranking. Omitted
-- selection is represented by nothing, never by the numeric value zero.

-- Deduplication: query_relevant never returns the same belief ID twice.
-- Text matches are collected first; each downstream belief is added only if
-- its ID is not already in the list (!matched.iter().any(|m| m.id == b.id)).
-- Additionally, get_downstream_beliefs uses SQL UNION which deduplicates
-- at the database level when a belief is reachable via both SUPPORTS and CAUSES.

-- Sorted-by-probability: results satisfy ∀ i < j, prob[i] ≥ prob[j].
-- Formalised via insertion sort over List Belief.

private
  data IsSortedByProb : List Belief → Set where
    sorted-[]   : IsSortedByProb []
    sorted-sing : ∀ b → IsSortedByProb (b ∷ [])
    sorted-cons : ∀ b x xs →
      Prob.pct (Belief.probability x) ≤ Prob.pct (Belief.probability b) →
      IsSortedByProb (x ∷ xs) →
      IsSortedByProb (b ∷ x ∷ xs)

  ¬≤⇒≤ : ∀ {m n : ℕ} → ¬ (m ≤ n) → n ≤ m
  ¬≤⇒≤ {m} {n} h with ≤-total n m
  ... | inj₁ n≤m = n≤m
  ... | inj₂ m≤n = ⊥-elim (h m≤n)

mutual
  private
    sort-step : Bool → Belief → Belief → List Belief → List Belief
    sort-step true  b x xs = b ∷ x ∷ xs
    sort-step false b x xs = x ∷ sort-insert b xs

  sort-insert : Belief → List Belief → List Belief
  sort-insert b [] = b ∷ []
  sort-insert b (x ∷ xs) =
    sort-step (Prob.pct (Belief.probability x) ≤ᵇ Prob.pct (Belief.probability b)) b x xs

private
  sort-insert-no : ∀ (b x : Belief) xs →
    ¬ (Prob.pct (Belief.probability x) ≤ Prob.pct (Belief.probability b)) →
    sort-insert b (x ∷ xs) ≡ x ∷ sort-insert b xs
  sort-insert-no b x xs h
    with Prob.pct (Belief.probability x) ≤ᵇ Prob.pct (Belief.probability b)
       | ≤ᵇ-reflects-≤ (Prob.pct (Belief.probability x)) (Prob.pct (Belief.probability b))
  ... | true  | ofʸ x≤b = ⊥-elim (h x≤b)
  ... | false | ofⁿ _   = refl

  sort-insert-sorted : ∀ (b : Belief) (xs : List Belief) →
    IsSortedByProb xs → IsSortedByProb (sort-insert b xs)
  sort-insert-sorted b [] _ = sorted-sing b
  sort-insert-sorted b (x ∷ []) (sorted-sing x)
    with Prob.pct (Belief.probability x) ≤ᵇ Prob.pct (Belief.probability b)
       | ≤ᵇ-reflects-≤ (Prob.pct (Belief.probability x)) (Prob.pct (Belief.probability b))
  ... | true  | ofʸ x≤b = sorted-cons b x [] x≤b (sorted-sing x)
  ... | false | ofⁿ x>b = sorted-cons x b [] (¬≤⇒≤ x>b) (sorted-sing b)
  sort-insert-sorted b (x ∷ x' ∷ xs) (sorted-cons .x .x' .xs x'≤x s')
    with Prob.pct (Belief.probability x) ≤ᵇ Prob.pct (Belief.probability b)
       | ≤ᵇ-reflects-≤ (Prob.pct (Belief.probability x)) (Prob.pct (Belief.probability b))
  ... | true  | ofʸ x≤b =
    sorted-cons b x (x' ∷ xs) x≤b (sorted-cons x x' xs x'≤x s')
  ... | false | ofⁿ x>b
    with Prob.pct (Belief.probability x') ≤ᵇ Prob.pct (Belief.probability b)
       | ≤ᵇ-reflects-≤ (Prob.pct (Belief.probability x')) (Prob.pct (Belief.probability b))
  ... | true  | ofʸ x'≤b =
    sorted-cons x b (x' ∷ xs) (¬≤⇒≤ x>b) (sorted-cons b x' xs x'≤b s')
  ... | false | ofⁿ x'>b =
    sorted-cons x x' (sort-insert b xs) x'≤x
      (subst IsSortedByProb (sort-insert-no b x' xs x'>b) (sort-insert-sorted b (x' ∷ xs) s'))

sort-by-prob : List Belief → List Belief
sort-by-prob []       = []
sort-by-prob (b ∷ bs) = sort-insert b (sort-by-prob bs)

sort-by-prob-sorted : ∀ (bs : List Belief) → IsSortedByProb (sort-by-prob bs)
sort-by-prob-sorted []       = sorted-[]
sort-by-prob-sorted (b ∷ bs) = sort-insert-sorted b (sort-by-prob bs) (sort-by-prob-sorted bs)
```
