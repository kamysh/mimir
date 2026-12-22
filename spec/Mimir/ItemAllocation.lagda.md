# Who assigns the identity of a reported item?

Allocate durable identities while preparing the accepted change. A temporary
position in the incoming list cannot identify an item after the author reorders
it.

A report supplies two local item keys. The database assigns a
persistent identity to each.

Using the keys globally makes unrelated observations compete for
names.

A local item key can recur when the caller corrects an experience. Allocating a new
UUID each time would break previous references. Treating the key as globally unique
would make unrelated experiences collide. `writeKey` and the lookup lemmas show why
the experience is part of the association.

```agda
{-# OPTIONS --safe #-}
-- Persistent item identity is allocated by PostgreSQL, before the canonical
-- LearningSchema/SourceReview/ItemOwnerBatch validators. The SQL result is an
-- explicit input, not a claim that random UUIDs can never collide. The unique
-- database constraint may refuse allocation. Caller IDs can only reuse rows.
module Mimir.ItemAllocation where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Mimir.UUIDGroups using (UUID; _≟UUID_)
open import Data.Product using (_×_; _,_; Σ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Mimir.Text using (Text)
open import Mimir.SourceReview using (_≟Text_)
open import Mimir.Validation using (Fault; fault; wrongIdentity; missingReference)
import Mimir.ItemOwners as Owners
import Mimir.LearningContracts as Contracts

Keys = UUID → Text → Maybe UUID

writeKey : UUID → Text → UUID → Keys → Keys
writeKey experience name identity before other key with other ≟UUID experience
... | no _ = before other key
... | yes _ with key ≟Text name
...   | no _ = before other key
...   | yes _ = just identity

writeOwn : ∀ experience name identity before →
  writeKey experience name identity before experience name ≡ just identity
writeOwn experience name identity before with experience ≟UUID experience
... | no impossible = ⊥-elim (impossible refl)
... | yes _ with name ≟Text name
...   | no impossible = ⊥-elim (impossible refl)
...   | yes _ = refl

writeOtherExperience : ∀ experience name identity before other key →
  other ≢ experience → writeKey experience name identity before other key ≡ before other key
writeOtherExperience experience name identity before other key different
  with other ≟UUID experience
... | yes same = ⊥-elim (different same)
... | no _ = refl

module OwnerStore = Contracts.OwnershipWith UUID (Maybe Owners.Owner) _≟UUID_

data Outcome : Set where
  refused : Fault → Outcome
  ready : UUID → Keys → Owners.Registry → Outcome

-- A supplied UUID is never used to create a row. Existing UUID-only clients
-- can still correct a recorded item when its reserved provenance agrees.
reuse : Keys → Owners.Registry → UUID → Owners.Owner → Outcome
reuse keys owners identity owner with owners identity
... | nothing = refused (fault [] missingReference "new items require a local key; PostgreSQL allocates UUIDs")
... | just old with Owners.ownerEqual owner old
...   | no _ = refused (fault [] wrongIdentity "item provenance is immutable")
...   | yes _ = ready identity keys owners

-- sqlIdentity is returned by INSERT ... DEFAULT ... RETURNING item_id. It is
-- consulted only for an unreserved (experience, key); retries use the ledger.
allocate : Keys → Owners.Registry → UUID → Text → Text → Text → UUID → Outcome
allocate keys owners experience name statement actor sqlIdentity with keys experience name
... | just identity = reuse keys owners identity (experience , statement , actor)
... | nothing with owners sqlIdentity
...   | just _ = refused (fault [] wrongIdentity "PostgreSQL item identity is occupied")
...   | nothing = ready sqlIdentity (writeKey experience name sqlIdentity keys)
    (OwnerStore.write sqlIdentity (just (experience , statement , actor)) owners)

-- Optional id+key readback must agree with the reservation. Supplying a new
-- UUID together with a key cannot turn it into an allocation instruction.
reuseKey : Keys → Owners.Registry → UUID → Text → UUID → Text → Text → Outcome
reuseKey keys owners experience name identity statement actor with keys experience name
... | nothing = refused (fault [] missingReference "new items must omit id")
... | just assigned with identity ≟UUID assigned
...   | no _ = refused (fault [] wrongIdentity "item key and UUID disagree")
...   | yes _ = reuse keys owners identity (experience , statement , actor)

newIdentityComesFromPostgreSQL : ∀ keys owners experience name statement actor sqlIdentity →
  keys experience name ≡ nothing → owners sqlIdentity ≡ nothing →
  allocate keys owners experience name statement actor sqlIdentity ≡
    ready sqlIdentity (writeKey experience name sqlIdentity keys)
      (OwnerStore.write sqlIdentity (just (experience , statement , actor)) owners)
newIdentityComesFromPostgreSQL keys owners experience name statement actor sqlIdentity absent unused
  rewrite absent | unused = refl

reservedKeyIgnoresNewSQLIdentity : ∀ keys owners experience name statement actor identity first second →
  keys experience name ≡ just identity →
  allocate keys owners experience name statement actor first ≡
    allocate keys owners experience name statement actor second
reservedKeyIgnoresNewSQLIdentity keys owners experience name statement actor identity first second found
  rewrite found = refl

sameKeyRetryStable : ∀ keys owners experience name statement actor identity →
  keys experience name ≡ just identity →
  owners identity ≡ just (experience , statement , actor) →
  ∀ sqlIdentity → allocate keys owners experience name statement actor sqlIdentity ≡
    ready identity keys owners
sameKeyRetryStable keys owners experience name statement actor identity found owned sqlIdentity
  rewrite found | owned with Owners.ownerEqual (experience , statement , actor) (experience , statement , actor)
... | no impossible = ⊥-elim (impossible refl)
... | yes _ = refl

unreservedUUIDCannotAllocate : ∀ keys owners identity owner → owners identity ≡ nothing →
  reuse keys owners identity owner ≡
    refused (fault [] missingReference "new items require a local key; PostgreSQL allocates UUIDs")
unreservedUUIDCannotAllocate keys owners identity owner unused rewrite unused = refl

-- Assessment-local references use precisely the enclosing experience's key
-- ledger. A missing reference refuses the whole plan; no partial list escapes.
data References (keys : Keys) (experience : UUID) : List Text → List UUID → Set where
  none : References keys experience [] []
  more : ∀ {name names identity identities} → keys experience name ≡ just identity →
    References keys experience names identities →
    References keys experience (name ∷ names) (identity ∷ identities)

```

Resolution must keep the number of references while replacing local names. A
matching length alone would still allow an identifier collision.
`allocationCollisionRefused` addresses that case, and the rollback results explain
why a failed attempt can retain neither half of a new key and owner pair.

```agda
resolveReferences : ∀ keys experience names → Fault ⊎ Σ (List UUID) (References keys experience names)
resolveReferences keys experience [] = inj₂ ([] , none)
resolveReferences keys experience (name ∷ names) with keys experience name in found
... | nothing = inj₁ (fault [] missingReference "unknown learning item key")
... | just identity with resolveReferences keys experience names
...   | inj₁ failure = inj₁ failure
...   | inj₂ (identities , supported) = inj₂ (identity ∷ identities , more found supported)

referenceCountExact : ∀ {keys experience names identities} → References keys experience names identities →
  length names ≡ length identities
referenceCountExact none = refl
referenceCountExact (more found remaining) rewrite referenceCountExact remaining = refl

allocationCollisionRefused : ∀ keys owners experience name statement actor sqlIdentity old →
  keys experience name ≡ nothing → owners sqlIdentity ≡ just old →
  allocate keys owners experience name statement actor sqlIdentity ≡
    refused (fault [] wrongIdentity "PostgreSQL item identity is occupied")
allocationCollisionRefused keys owners experience name statement actor sqlIdentity old absent occupied
  rewrite absent | occupied = refl

-- Publication occurs only with the enclosing experience/review commit. Later
-- validation failure rolls back both the reservation and all review effects.
data Commit : Set where aborted committed : Commit

finishKeys : Keys → Outcome → Commit → Keys
finishKeys before result aborted = before
finishKeys before (refused _) committed = before
finishKeys before (ready identity proposed owners) committed = proposed

finishOwners : Owners.Registry → Outcome → Commit → Owners.Registry
finishOwners before result aborted = before
finishOwners before (refused _) committed = before
finishOwners before (ready identity keys proposed) committed = proposed

abortPreservesKeys : ∀ before result → finishKeys before result aborted ≡ before
abortPreservesKeys before result = refl

abortPreservesOwners : ∀ before result → finishOwners before result aborted ≡ before
abortPreservesOwners before result = refl
```
