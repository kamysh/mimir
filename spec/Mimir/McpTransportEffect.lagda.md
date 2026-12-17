# What does a transport owe its caller?

Sending and receiving bytes establish only communication. Neither action by
itself establishes that a requested business change occurred.

A write succeeds but flushing the reply fails. Delivery remains
unconfirmed.

Treating successful serialization as delivery misses failures in
buffered output.

Serialization can return either a fault or bytes. A receive action must instead
supply the line reader’s own reply. Giving both operations one untyped result would
force every continuation to check impossible combinations. `Reply` computes the
expected type from the `Effect` constructor, leaving send and receive details with
their respective modules.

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
