{-# OPTIONS --safe --without-K #-}
-- Kronecker products of integer matrices, computed by `refl`.
module Matrix.KroneckerExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Kronecker +-*-commutativeSemiring

-- A = [[1, 2], [3, 4]], B = [[0, 5], [6, 7]].
A B : Matrix 2 2
A 0F 0F = 1
A 0F 1F = 2
A 1F 0F = 3
A 1F 1F = 4
B 0F 0F = 0
B 0F 1F = 5
B 1F 0F = 6
B 1F 1F = 7

-- Row 1 of A ⊗ B is (6, 7, 12, 14): index 1 = combine 0 1.
row1 : map ((A ⊗ B) 1F) (0F ∷ 1F ∷ 2F ∷ 3F ∷ []) ≡ 6 ∷ 7 ∷ 12 ∷ 14 ∷ []
row1 = refl

-- tr (A ⊗ B) = tr A · tr B = 5 · 7.
trace-example : tr (A ⊗ B) ≡ 35
trace-example = refl

-- Entry (3, 0) of the Kronecker square of A: A 1 0 · A 1 0 = 9.
square-entry : power 2 A 3F 0F ≡ 9
square-entry = refl
