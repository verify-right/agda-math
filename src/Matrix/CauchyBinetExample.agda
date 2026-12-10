{-# OPTIONS --safe --without-K #-}
-- Over ℤ: A = [[1, 2, 3], [4, 5, 6]] (2 × 3) and B = Aᵀ (3 × 2).
-- det(AAᵀ) = det [[14, 32], [32, 77]] = 54, and the three 2 × 2 minors of
-- A are −3, −6, −3, with squares summing to 9 + 36 + 9 = 54.
module Matrix.CauchyBinetExample where

open import Data.Fin.Base using (Fin; zero; suc)
import Data.Integer.Base
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Determinant +-*-commutativeRing
open import Matrix.CauchyBinet +-*-commutativeRing

rowA₁ rowA₂ : Row 3
rowA₁ zero = + 1
rowA₁ (suc zero) = + 2
rowA₁ (suc (suc zero)) = + 3
rowA₂ zero = + 4
rowA₂ (suc zero) = + 5
rowA₂ (suc (suc zero)) = + 6

A : Vec (Row 3) 2
A = rowA₁ ∷ rowA₂ ∷ []

-- Rows of B = Aᵀ.
B : Fin 3 → Row 2
B l zero = rowA₁ l
B l (suc zero) = rowA₂ l

gram : D (rows-times A B) ≡ + 54
gram = refl

minors : box {d = 2} (λ S → increasing-weight S Data.Integer.Base.* (D (map B S) Data.Integer.Base.* D (map (restrict S) A))) ≡ + 54
minors = refl

formula : D (rows-times A B) ≡ box {d = 2} (λ S → increasing-weight S Data.Integer.Base.* (D (map B S) Data.Integer.Base.* D (map (restrict S) A)))
formula = cauchy-binet A B
