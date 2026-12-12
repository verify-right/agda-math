{-# OPTIONS --safe --without-K #-}
-- b₀ = (1, 1), b₁ = (1, 0) over ℚ: det [[2, 1], [1, 1]] = 1 = 2 · ½ = ‖b*₀‖²‖b*₁‖².
module Lattice.GramDeterminantProductExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Lattice.Rational using (division; dot; anisotropic)
open import Matrix.Determinant +-*-commutativeRing using (det)
open import Lattice.GramDeterminantProduct +-*-commutativeRing division (dot 2) using (gram; gram-product)

B : Fin 2 → Fin 2 → ℚ
B zero zero = + 1 / 1
B zero (suc zero) = + 1 / 1
B (suc zero) zero = + 1 / 1
B (suc zero) (suc zero) = 0ℚ

_ : det (gram B) ≡ + 1 / 1
_ = refl

certified = gram-product (anisotropic 2) B
