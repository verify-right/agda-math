{-# OPTIONS --safe --without-K #-}

-- Grow-only counters over n replicas (see Distributed.Pointwise).
import Data.Nat.Base

module Distributed.GCounter (n : Data.Nat.Base.ℕ) where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Relation.Nullary.Decidable.Core using (does)
open import Data.Bool.Base using (if_then_else_)
open import Distributed.Pointwise using (pointwise)
open import Distributed.StateCRDTExample using (MaxRegister)

Lattice = pointwise (Fin n) MaxRegister

open import Distributed.StateCRDT Lattice public

-- Replica i increments its own entry.
increment : Fin n → (Fin n → ℕ) → Fin n → ℕ
increment i f j = if does (j ≟ i) then suc (f j) else f j

-- The counter's value.
value : (Fin n → ℕ) → ℕ
value = sum′ n
  where
  sum′ : ∀ m → (Fin m → ℕ) → ℕ
  sum′ Data.Nat.Base.zero f = 0
  sum′ (suc m) f = f Data.Fin.Base.zero + sum′ m (λ k → f (Data.Fin.Base.suc k))
