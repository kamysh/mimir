# What must a valid notification setup contain?

Require the information needed to prepare the chosen notification. A daily
summary and an outstanding decision have different reasons for being sent.

A reminder needs enough information to identify the open decision.
A daily summary serves a different purpose.

A single loose set of optional fields is easy to extend but
permits incomplete messages.

A summary is used where a single line must identify the problem. Detail can carry
more context. A common free-form string validator would admit characters in
identifiers that belong only in descriptive text. Compare `IdentifierChar` and
`DetailChar` with the summary check. `validEventNeverRejected` establishes
completeness relative to those predicates, without assessing the usefulness of the
advice.

```agda
{-# OPTIONS --safe #-}
module Mimir.NotificationSchema where

open import Data.Char using (Char; toℕ; _≟_)
open import Data.Empty using (⊥)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (_≤_; _≤?_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable.Core using (_×-dec_; _⊎-dec_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Mimir.Text
open import Mimir.CharacterRules using (Control; control?; NoControls; noControls?; TokenValid; tokenValid?)
open import Mimir.Collections using (all?; negate)
open import Mimir.NotificationIncident using (Event; Status; failure; progress; recovery)
open import Mimir.Validation

AsciiAlphaNumeric : Char → Set
AsciiAlphaNumeric c = (48 ≤ toℕ c × toℕ c ≤ 57) ⊎
  ((65 ≤ toℕ c × toℕ c ≤ 90) ⊎ (97 ≤ toℕ c × toℕ c ≤ 122))

asciiAlphaNumeric? : ∀ c → Dec (AsciiAlphaNumeric c)
asciiAlphaNumeric? c = ((48 ≤? toℕ c) ×-dec (toℕ c ≤? 57)) ⊎-dec
  (((65 ≤? toℕ c) ×-dec (toℕ c ≤? 90)) ⊎-dec ((97 ≤? toℕ c) ×-dec (toℕ c ≤? 122)))

IdentifierChar : Char → Set
IdentifierChar c = AsciiAlphaNumeric c ⊎ (c ≡ '-' ⊎ (c ≡ '_' ⊎ c ≡ '.'))

identifierChar? : ∀ c → Dec (IdentifierChar c)
identifierChar? c = asciiAlphaNumeric? c ⊎-dec ((c ≟ '-') ⊎-dec ((c ≟ '_') ⊎-dec (c ≟ '.')))

Identifier : Text → Set
Identifier text = Nonempty text × All IdentifierChar text

identifier? : ∀ text → Dec (Identifier text)
identifier? text = nonempty? text ×-dec all? identifierChar? text

Summary : Text → Set
Summary text = Nonblank text × NoControls text

summary? : ∀ text → Dec (Summary text)
summary? text = nonblank? text ×-dec noControls? text

DetailChar : Char → Set
DetailChar c = c ≡ '\n' ⊎ (Control c → ⊥)

detailChar? : ∀ c → Dec (DetailChar c)
detailChar? c = (c ≟ '\n') ⊎-dec negate (control? c)

Details : Maybe Text → Set
Details nothing = ⊤
Details (just text) = Nonempty text × All DetailChar text

checkDetails : ∀ details → Checked (Details details)
checkDetails nothing = accepted tt
checkDetails (just text) = combine
  (check (fault [] emptyText "notification details must not be empty") (nonempty? text))
  (check (fault [] malformedInput "notification details contain a control other than LF") (all? detailChar? text))

StatusValid : Status → Set
StatusValid (failure code summary) = Identifier code × Summary summary
StatusValid progress = ⊤
StatusValid recovery = ⊤

checkStatus : ∀ status → Checked (StatusValid status)
checkStatus (failure code summary) = combine
  (at (key "code") (check (fault [] malformedInput "invalid notification code") (identifier? code)))
  (at (key "summary") (check (fault [] malformedInput "invalid notification summary") (summary? summary)))
checkStatus progress = accepted tt
checkStatus recovery = accepted tt

EventValid : Event → Set
EventValid e = Identifier (Event.source e) × (TokenValid (Event.incidentKey e) ×
  (StatusValid (Event.status e) × Details (Event.details e)))

checkEvent : ∀ e → Checked (EventValid e)
checkEvent e = combine
  (at (key "source") (check (fault [] malformedInput "invalid notification source") (identifier? (Event.source e))))
  (combine (at (key "incident_key") (check (fault [] malformedInput "invalid notification incident key")
      (tokenValid? (Event.incidentKey e))))
    (combine (at (key "status") (checkStatus (Event.status e)))
      (at (key "details") (checkDetails (Event.details e)))))

validEventNeverRejected : ∀ e → EventValid e → reported (checkEvent e) ≡ []
validEventNeverRejected e = noFalseRejection (checkEvent e)
```
