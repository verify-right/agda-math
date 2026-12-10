{-# OPTIONS --safe --without-K #-}
-- The group Z/2 as Fin 2, χ(r) = (−1)ʳ over ℚ. Translation by 1 swaps the
-- two elements and multiplies χ by c = −1; u = −1/2 inverts c − 1 = −2,
-- so χ(0) + χ(1) = 0. On vectors x ∈ (Z/2)², the sum of (−1)^(x₀) =
-- χ(x₀)·1 vanishes because its first factor sum does.
module Fourier.CharacterSumExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Permutation using (transpose)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Base using (ℚ; _/_; 1ℚ; _*_; _+_; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Fourier.CharacterSum QP.+-*-commutativeRing

χ : Fin 2 → ℚ
χ zero = 1ℚ
χ (suc zero) = -[1+ 0 ] / 1

cancel : χ zero + (χ (suc zero) + 0ℚ) ≡ 0ℚ
cancel = vanish χ (transpose zero (suc zero)) (-[1+ 0 ] / 1) (λ { zero → refl ; (suc zero) → refl }) (-[1+ 0 ] / 2) refl

f : Fin 2 → Fin 2 → ℚ
f zero = χ
f (suc zero) _ = 1ℚ

vector-sum : sumVec 2 (λ x → prod (λ i → f i (x i))) ≡ 0ℚ
vector-sum = sum-product-vanish 2 f zero cancel
