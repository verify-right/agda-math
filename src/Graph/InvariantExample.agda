{-# OPTIONS --safe --without-K #-}
-- States 0–3, transitions 0 → 1 → 0 and 2 → 3, initial state 0, bad
-- state 3. The certificate S = {0, 1} passes the check (`certificate`),
-- so 3 is unreachable from 0 (`safe`). Making 2 initial breaks safety
-- (`unsafe`).
module Graph.InvariantExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes; from-no)

R : Fin 4 → Fin 4 → Bool
R 0F 1F = true
R 1F 0F = true
R 2F 3F = true
R _ _ = false

bad : Fin 4 → Bool
bad 3F = true
bad _ = false

module First where
  init : Fin 4 → Bool
  init 0F = true
  init _ = false

  open import Graph.Invariant R init bad

  S : Fin 4 → Bool
  S 0F = true
  S 1F = true
  S _ = false

  certificate : Invariant S
  certificate = from-yes (invariant? S)

  safe : Safe
  safe = sound certificate

module Second where
  init : Fin 4 → Bool
  init 2F = true
  init _ = false

  open import Graph.Invariant R init bad

  unsafe : ¬ Safe
  unsafe = from-no safe?
