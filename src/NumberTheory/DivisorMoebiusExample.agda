{-# OPTIONS --safe --without-K #-}
-- n = 12 = 2²·3, exponents (2, 1), f(d) = d:
--   ζ f(12) = σ(12) = 28, μ f(12) = φ(12) = 4, and Σ_{d∣12} φ(d) = 12.
module NumberTheory.DivisorMoebiusExample where

open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as ℤP
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.DivisorMoebius ℤP.+-*-commutativeRing

divisor : Exponents 2 → ℤ
divisor (i ∷ j ∷ []) = + (2 ^ i) * + (3 ^ j)

sigma : zeta divisor (2 ∷ 1 ∷ []) ≡ + 28
sigma = refl

phi : moebius divisor (2 ∷ 1 ∷ []) ≡ + 4
phi = refl

gauss : zeta (moebius divisor) (2 ∷ 1 ∷ []) ≡ + 12
gauss = refl

inversion = zeta-moebius divisor (2 ∷ 1 ∷ [])
