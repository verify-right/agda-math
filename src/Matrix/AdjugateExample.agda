{-# OPTIONS --safe --without-K #-}
-- A = [[2, 1, 0], [1, 3, 1], [0, 1, 4]] over ℤ, det A = 18. The adjugate
-- satisfies (A·adj A)₀₀ = 18 and (A·adj A)₀₁ = 0 (computed, and as
-- instances of the theorems).
module Matrix.AdjugateExample where

open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Matrix.Adjugate ZP.+-*-commutativeRing
open import Matrix.Base ZP.+-*-semiring using (_·_)

A : Fin 3 → Fin 3 → ℤ
A 0F 0F = + 2
A 0F 1F = + 1
A 1F 0F = + 1
A 1F 1F = + 3
A 1F 2F = + 1
A 2F 1F = + 1
A 2F 2F = + 4
A _ _ = + 0

determinant : det A ≡ + 18
determinant = refl

diagonal : (A · adj A) 0F 0F ≡ + 18
diagonal = adjugate-diagonal A 0F

off : (A · adj A) 0F 1F ≡ + 0
off = adjugate-off A 0F 1F (λ ())
