# How does a project choice stay with its session?

A session can name its project once and reuse that selection for later
suggestions. Prompt and tool activity can supply relevant context. Before
stopping, surface working notes that still need consolidation. A repeated stop
must allow exit. Missing optional context must not trap the session.

**Example.** Two sessions are open for different projects. A note from the first
must not interrupt the second solely because both sessions share a database. A
global note can still be relevant to both.

**Tradeoffs.** One machine-wide project setting is easy to configure but lets
concurrent sessions overwrite each other. Session scope requires an identifier and
keeps their decisions independent.

## Choosing a project once

A prompt and a tool request can run in separate processes. Associate the
choice with their common session identifier. A directory named Dev might
hold a project called Birch. Inferring the project from that directory
could hide exactly the requested evidence. When there is no selection,
leave the search unscoped. This favors recall and may include other projects.
See [hook behavior](HookProtocol.lagda.md) for file access and exit decisions.
The stop check uses a separate explicit or directory-based choice.

## Formal specification

```agda
{-# OPTIONS --safe #-}
module Mimir.Session where

open import Data.String  using (String; _≟_)
open import Data.Maybe   using (Maybe; just; nothing)
open import Data.List    using (List; _∷_; []; length)
open import Data.Nat     using (ℕ; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans)
open import Data.Bool    using (Bool; true; false; not)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (does)

open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
open import Data.Empty using (⊥-elim)

SessionId   : Set
SessionId   = String

ProjectName : Set
ProjectName = String

SessionProjectStore : Set
SessionProjectStore = List (SessionId × ProjectName)

matchesSession : SessionId → SessionId × ProjectName → Bool
matchesSession sid (s , _) = does (s ≟ sid)

removeSession : SessionId → SessionProjectStore → SessionProjectStore
removeSession sid []       = []
removeSession sid (e ∷ es) with matchesSession sid e
... | true  = removeSession sid es
... | false = e ∷ removeSession sid es

private
  n≤suc-n-sess : ∀ n → n ≤ Data.Nat.suc n
  n≤suc-n-sess Data.Nat.zero    = z≤n
  n≤suc-n-sess (Data.Nat.suc m) = s≤s (n≤suc-n-sess m)

-- removeSession never increases the store size (same proof shape as
-- Documents.removeSummary-smaller).
removeSession-smaller :
  ∀ (sid : SessionId) (store : SessionProjectStore) →
  length (removeSession sid store) ≤ length store
removeSession-smaller sid []       = z≤n
removeSession-smaller sid (e ∷ es) with matchesSession sid e
... | true  = ≤-trans (removeSession-smaller sid es) (n≤suc-n-sess (length es))
... | false = s≤s (removeSession-smaller sid es)

setSessionProject : SessionId → ProjectName → SessionProjectStore → SessionProjectStore
setSessionProject sid proj store = (sid , proj) ∷ removeSession sid store

getSessionProject : SessionId → SessionProjectStore → Maybe ProjectName
getSessionProject sid []       = nothing
getSessionProject sid (e ∷ es) with matchesSession sid e
... | true  = just (proj₂ e)
... | false = getSessionProject sid es

```

## Correcting a choice

If the same session first selected Birch and later selects Elm, a later
prompt must read Elm. Remove every older entry for this session. Appending
a newer value could make a first-match reader return Birch. Prepending alone
fixes that lookup but leaves duplicate records. Removing previous entries
requires a pass over the logical store and leaves exactly one choice.
The other sessions retain their lookups even when the initial store contains
duplicates. This describes a successful update. A failed file write supplies
no such guarantee.

```agda
count : SessionId → SessionProjectStore → ℕ
count id [] = 0
count id (e ∷ rest) with matchesSession id e
... | true = Data.Nat.suc (count id rest)
... | false = count id rest

removed : ∀ id store → count id (removeSession id store) ≡ 0
removed id [] = refl
removed id (e ∷ rest) with matchesSession id e in eq
... | true = removed id rest
... | false rewrite eq = removed id rest

decidesYes : ∀ {P : Set} (choice : Dec P) → P → does choice ≡ true
decidesYes (yes _) _ = refl
decidesYes (no impossible) witness = ⊥-elim (impossible witness)

decidesNo : ∀ {P : Set} (choice : Dec P) → (P → Data.Empty.⊥) → does choice ≡ false
decidesNo (yes witness) impossible = ⊥-elim (impossible witness)
decidesNo (no _) _ = refl

matchSelf : ∀ id name → matchesSession id (id , name) ≡ true
matchSelf id name = decidesYes (id ≟ id) refl

missOther : ∀ id other name → id ≢ other → matchesSession other (id , name) ≡ false
missOther id other name = decidesNo (id ≟ other)

exactlyOne : ∀ id name store → count id (setSessionProject id name store) ≡ 1
exactlyOne id name store rewrite matchSelf id name = cong Data.Nat.suc (removed id store)

latestChoice : ∀ id name store → getSessionProject id (setSessionProject id name store) ≡ just name
latestChoice id name store rewrite matchSelf id name = refl

otherLookup : ∀ id other store → id ≢ other →
  getSessionProject other (removeSession id store) ≡ getSessionProject other store
otherLookup id other [] different = refl
otherLookup id other ((key , name) ∷ rest) different with key ≟ id
... | no neq rewrite missOther key id name neq with matchesSession other (key , name)
...   | true = refl
...   | false = otherLookup id other rest different
otherLookup id other ((key , name) ∷ rest) different | yes refl
  rewrite matchSelf key name | missOther key other name different = otherLookup key other rest different

independent : ∀ id other name store → id ≢ other →
  getSessionProject other (setSessionProject id name store) ≡ getSessionProject other store
independent id other name store different rewrite missOther id other name different =
  otherLookup id other store different
```
