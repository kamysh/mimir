# Which input lines contain work?

Frame input before interpreting its text. Whitespace around a request can be
removed without changing spaces inside a quoted statement.

A blank line precedes a valid request. Ignore the blank line and
keep the request.

Trimming all Unicode whitespace would also accept characters
outside the JSON grammar.

A line of ASCII whitespace is idle. Pass every other line intact to the
strict JSON reader. For example, a nonbreaking space before an object
is a parse error. Removing Unicode whitespace would accept data the
JSON grammar rejects. A blank line has no parse or dispatch effects.

Check object members before normalizing them. In a request with two IDs
taking the last one could send a result to the wrong caller. Reject a
repeated name at any depth, including an object nested in an array. This
costs a check per object. The decoder must expose all members or reject
duplicates itself. A duplicate is a parse failure. The synthetic location
zero means that the library supplied no source coordinates.

Splitting a stream and parsing an object have different error boundaries. A blank
line need not become a request, malformed UTF-8 cannot be interpreted as JSON, and
valid text can still contain an invalid object. `BodyOutcome` preserves enough
information for the loop to choose among those cases. The duplicate-key predicates
make the input assumptions visible before field lookup.

```agda
{-# OPTIONS --safe #-}
-- Mimir frames one line and checks for blank input before asking the standard JSON
-- parser. The supplied library owns UTF-8 admission and complete JSON syntax.
import Mimir.StandardLibrary
module Mimir.McpInput (library : Mimir.StandardLibrary.Contract) where

open import Data.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Mimir.Bits using (Byte)
open import Mimir.Text using (Text; member)
open import Data.Char using (toℕ)
open import Data.Bool using (Bool; true; false; _∧_)
import Mimir.StandardLibrary as Library
import Mimir.ReadLine as Lines
import Mimir.StructuredValue as JSON
import Mimir.McpEnvelope as Envelope

data BodyOutcome (input : Text) : Set where
  blank : input ≡ [] → BodyOutcome input
  accepted : JSON.Value → BodyOutcome input
  rejected : Library.JSONError → BodyOutcome input
  panicked : Text → BodyOutcome input

open import Data.Product using (_×_; _,_)
open import Data.String using (toList)
open import Mimir.SourceReview using (_≟Text_)
open import Relation.Nullary using (yes; no)

absentKey : Text → List (Text × JSON.Value) → Bool
absentKey name [] = true
absentKey name ((key , _) ∷ more) with name ≟Text key
... | yes _ = false
... | no _ = absentKey name more

mutual
  unique : JSON.Value → Bool
  unique (JSON.object fields) = distinct fields
  unique (JSON.array values) = uniqueArray values
  unique _ = true

  uniqueArray : List JSON.Value → Bool
  uniqueArray [] = true
  uniqueArray (v ∷ vs) = unique v ∧ uniqueArray vs

  distinct : List (Text × JSON.Value) → Bool
  distinct [] = true
  distinct ((key , v) ∷ more) = absentKey key more ∧ unique v ∧ distinct more

fromJSON : ∀ {input} → Library.JSONResult → BodyOutcome input
fromJSON (Library.parsed value) with unique value
... | true = accepted value
... | false = rejected (Library.jsonError (toList "duplicate key") 0 0)
fromJSON (Library.rejected error) = rejected error
fromJSON (Library.panicked message) = panicked message

acceptedKeysUnique : ∀ input raw value → fromJSON {input} raw ≡ accepted value → unique value ≡ true
acceptedKeysUnique input (Library.rejected _) value ()
acceptedKeysUnique input (Library.panicked _) value ()
acceptedKeysUnique input (Library.parsed v) value same with unique v in checked | same
... | false | ()
... | true | refl = checked

blankLine : Text → Bool
blankLine [] = true
blankLine (c ∷ cs) = member (toℕ c) (9 ∷ 10 ∷ 12 ∷ 13 ∷ 32 ∷ []) ∧ blankLine cs

body : Text → Text
body text with blankLine text
... | true = []
... | false = text

data Outcome (input : List Byte) : Set where
  eof : input ≡ [] → Outcome input
  invalidUTF8 : Lines.Line input → Text → Outcome input
  line : (framed : Lines.Line input) → (text : Text) → BodyOutcome (body text) → Outcome input

```

Consider a pair of spaces inside a quoted passage. Removing whitespace from the
whole value would alter the evidence. Follow `trimmed` into `readBody` to see where
surrounding whitespace is handled and where the library takes responsibility for the
bytes.

```agda
module Parser where
  trimmed : ∀ text → BodyOutcome text
  trimmed [] = blank refl
  trimmed text@(_ ∷ _) = fromJSON
    (Library.Contract.requestJSON library (Library.Contract.encodeUTF8 library text))

  acceptedInput : ∀ input value → trimmed input ≡ accepted value →
    (Library.Contract.requestJSON library (Library.Contract.encodeUTF8 library input) ≡ Library.parsed value) ×
    (unique value ≡ true)
  acceptedInput [] value ()
  acceptedInput input@(_ ∷ _) value proof
    with Library.Contract.requestJSON library (Library.Contract.encodeUTF8 library input) | proof
  ... | Library.rejected _ | ()
  ... | Library.panicked _ | ()
  ... | Library.parsed raw | same with unique raw in distinctKeys | same
  ...   | false | ()
  ...   | true | refl = refl , distinctKeys

  readBody : ∀ text → BodyOutcome (body text)
  readBody text = trimmed (body text)

  read : ∀ input → Outcome input
  read input with Lines.decode library input
  ... | Lines.eof empty = eof empty
  ... | Lines.invalidUTF8 framed error = invalidUTF8 framed error
  ... | Lines.success framed text = line framed text (readBody text)

request : JSON.Value → Envelope.Request
request = Envelope.extract

command : JSON.Value → Envelope.Command
command value = Envelope.dispatch (request value)
```
