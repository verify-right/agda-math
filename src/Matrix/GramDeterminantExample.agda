{-# OPTIONS --safe --without-K #-}
-- Over ℤ: A = [[1, 0, 2], [0, 1, 3]]. AAᵀ = [[5, 6], [6, 10]] has
-- determinant 14; the 2 × 2 minors of A are 1, 3, −2, and 1 + 9 + 4 = 14.
module Matrix.GramDeterminantExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _*_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Determinant +-*-commutativeRing using (Row; D; box; rows-times)
open import Matrix.CauchyBinet +-*-commutativeRing using (restrict; increasing-weight)
open import Matrix.GramDeterminant +-*-commutativeRing

row₁ row₂ : Row 3
row₁ zero = + 1
row₁ (suc zero) = + 0
row₁ (suc (suc zero)) = + 2
row₂ zero = + 0
row₂ (suc zero) = + 1
row₂ (suc (suc zero)) = + 3

A : Vec (Row 3) 2
A = row₁ ∷ row₂ ∷ []

det-AAᵀ : D (rows-times A (transposed A)) ≡ + 14
det-AAᵀ = refl

squares : box {d = 2} (λ S → increasing-weight S * (D (map (restrict S) A) * D (map (restrict S) A))) ≡ + 14
squares = refl

identity : D (rows-times A (transposed A)) ≡ box {d = 2} (λ S → increasing-weight S * (D (map (restrict S) A) * D (map (restrict S) A)))
identity = gram A
