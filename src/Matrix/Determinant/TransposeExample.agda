{-# OPTIONS --safe --without-K #-}
-- Over ℤ: A = [[2, 0, 1], [1, 3, 0], [4, 1, 5]] has det A = det Aᵀ = 19.
-- The word (2, 0, 1) has the inverse (1, 2, 0), and both have sign 1.
module Matrix.Determinant.TransposeExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Sum.Base using ([_,_]′)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Determinant +-*-commutativeRing using (det)
open import Matrix.Determinant.Sign +-*-commutativeRing using (ε)
open import Matrix.Determinant.Transpose +-*-commutativeRing

A : Fin 3 → Fin 3 → ℤ
A i j = lookup (lookup rows i) j
  where
  rows : Vec (Vec ℤ 3) 3
  rows = (+ 2 ∷ + 0 ∷ + 1 ∷ []) ∷ (+ 1 ∷ + 3 ∷ + 0 ∷ []) ∷ (+ 4 ∷ + 1 ∷ + 5 ∷ []) ∷ []

det-A : det A ≡ + 19
det-A = refl

det-Aᵀ : det (λ i j → A j i) ≡ + 19
det-Aᵀ = refl

transposed : det (λ i j → A j i) ≡ det A
transposed = det-transpose A

σ : Vec (Fin 3) 3
σ = suc (suc zero) ∷ zero ∷ suc zero ∷ []

σ⁻¹ : Vec (Fin 3) 3
σ⁻¹ = suc zero ∷ suc (suc zero) ∷ zero ∷ []

-- `classify` finds the inverse word (a repeated letter would return σ).
inverse-word : [ (λ (_ : Repeat (lookup σ)) → σ) , (λ h → tabulate (Inverse.inv h)) ]′ (classify (lookup σ)) ≡ σ⁻¹
inverse-word = refl

signs : ε σ ≡ ε σ⁻¹
signs = refl
