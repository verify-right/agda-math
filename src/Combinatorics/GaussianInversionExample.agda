{-# OPTIONS --safe --without-K #-}
-- Gaussian inversion over ℤ at q = 2. With B_k = k + 1 and
-- A_m = Σ_k [m, k]₂ B_k, the inverse transform recovers B_3 = 4.
module Combinatorics.GaussianInversionExample where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Base using (_*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Combinatorics.GaussianInversion ℤP.+-*-commutativeRing (+ 2)
open import Combinatorics.QBinomial (CommutativeRing.commutativeSemiring ℤP.+-*-commutativeRing) (+ 2) using (binom; sum)
open import Data.Nat.Base using (_∸_)

B A : ℕ → ℤ
B k = + suc k
A m = sum (suc m) (λ k → binom m k * B k)

inverse-matrix : inner 3 1 ≡ + 0
inverse-matrix = refl

recovered : sum 4 (λ k → μ (3 ∸ k) * binom 3 k * A k) ≡ + 4
recovered = refl

theorem : sum 4 (λ k → μ (3 ∸ k) * binom 3 k * A k) ≡ B 3
theorem = inversion A B (λ m → refl) 3
