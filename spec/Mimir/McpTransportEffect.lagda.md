# What does a transport owe its caller?

Sending and receiving bytes establish only communication. Neither action by
itself establishes that a requested business change occurred.

Keep message boundaries intact across partial reads and writes. Associate each
response with its request. A notification supplies no request result. Stop
accepting work on closure and settle previously admitted work under the shutdown
policy. Delivery failure alone cannot establish the outcome of a write.

**Example.** A client receives half a response and then a notice for a different
request. It cannot treat either as confirmation. It must obtain the complete
matching response or recover the actual outcome.

**Tradeoffs.** Assuming one read per message is simpler but fails when a stream
splits a record. Explicit framing and matching require buffering and protect
against attributing a reply to the wrong operation.

## Formal specification

```agda
{-# OPTIONS --safe #-}
-- Transport effects and their replies do not depend on numeric conversion.
module Mimir.McpTransportEffect where

open import Data.List using (List)
open import Data.Sum using (_⊎_)
open import Mimir.Bits using (Byte)
open import Mimir.Text using (Text)
open import Mimir.Validation using (Fault)
import Mimir.StructuredValue as V
import Mimir.McpClientLine as Line
import Mimir.McpSendBytes as Send

data Effect : Set where
  serialize : Text → Text → V.Value → Effect
  sending : Send.Effect → Effect
  receiving : Line.Effect → Effect

Reply : Effect → Set
Reply (serialize identity method params) = Fault ⊎ List Byte
Reply (sending operation) = Send.Reply operation
Reply (receiving operation) = Line.Reply operation
```
