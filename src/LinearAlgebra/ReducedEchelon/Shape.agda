{-# OPTIONS --safe --without-K #-}
-- The type of k × n reduced echelon matrices with entries in A, built by
-- prepending columns. It needs no algebraic structure on A. Entries,
-- row spaces and uniqueness are in `LinearAlgebra.ReducedEchelon`.
--   * `pivot E`: a new column starting a new row (1, 0, …, 0); the column
--     is the unit vector of that row.
--   * `free v E`: a new column with arbitrary entries v ∈ Aᵏ.
module LinearAlgebra.ReducedEchelon.Shape (A : Set) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec)

data RREF : ℕ → ℕ → Set where
  []    : RREF zero zero
  pivot : ∀ {n k} → RREF n k → RREF (suc n) (suc k)
  free  : ∀ {n k} → Vec A k → RREF n k → RREF (suc n) k
