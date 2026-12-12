------------------------------------------------------------------------
-- Lamport clocks and the clock condition
--
-- Happened-before is the transitive closure of a relation _⇒_ of direct
-- causal edges (program order within a process and message send →
-- receive).  If a timestamp function strictly increases along every
-- direct edge, it strictly increases along happened-before
-- (`clock-condition`).  Lamport's update rules give such timestamps:
-- a local or send event gets c + 1, and receiving a message stamped m
-- gets max(c, m) + 1, which exceeds both the previous local clock and
-- the sender's stamp (`local-step`, `receive-after-local`,
-- `receive-after-send`).
--
-- The converse fails: C(a) < C(b) does not imply that a happened
-- before b; vector clocks (Distributed.Pointwise) characterise it.
--
-- Reference: L. Lamport, "Time, clocks, and the ordering of events in a
-- distributed system", CACM 21(7), 1978, doi:10.1145/359545.359563,
-- Clock Condition and implementation rules IR1, IR2.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Distributed.Lamport where

open import Level using (Level)
open import Data.Nat.Base using (ℕ; suc; _<_; _⊔_; s≤s)
import Data.Nat.Properties as ℕP
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Construct.Closure.Transitive using (TransClosure; [_]; _∷_)

clock-condition : ∀ {e r} {E : Set e} {_⇒_ : Rel E r} (C : E → ℕ) →
  (∀ {a b} → a ⇒ b → C a < C b) →
  ∀ {a b} → TransClosure _⇒_ a b → C a < C b
clock-condition C edge [ a⇒b ]      = edge a⇒b
clock-condition C edge (a⇒b ∷ rest) = ℕP.<-trans (edge a⇒b) (clock-condition C edge rest)

-- Lamport's rules.
local : ℕ → ℕ
local c = suc c

receive : ℕ → ℕ → ℕ
receive c m = suc (c ⊔ m)

local-step : ∀ c → c < local c
local-step c = ℕP.n<1+n c

receive-after-local : ∀ c m → c < receive c m
receive-after-local c m = s≤s (ℕP.m≤m⊔n c m)

receive-after-send : ∀ c m → m < receive c m
receive-after-send c m = s≤s (ℕP.m≤n⊔m c m)
