{-# OPTIONS --safe --without-K #-}
-- n = 12 = 2²·3, exponents (2, 1), f(d) = d:
--   ζ f(12) = σ(12) = 28, μ f(12) = φ(12) = 4, and Σ_{d∣12} φ(d) = 12.
module NumberTheory.DivisorMoebiusExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _*_)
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

-- Ramanujan sums with primes (2, 3): c₁₂(m) for m = 1, 6, 12 is 0, −4, 4
-- (c₁₂(6) = μ(6)·2 + μ(2)·6).
open Ramanujan (+ 2 ∷ + 3 ∷ [])

c12 : ramanujan (2 ∷ 1 ∷ []) (0 ∷ 0 ∷ []) ∷ ramanujan (2 ∷ 1 ∷ []) (1 ∷ 1 ∷ []) ∷ ramanujan (2 ∷ 1 ∷ []) (2 ∷ 1 ∷ []) ∷ []
    ≡ + 0 ∷ -[1+ 3 ] ∷ + 4 ∷ []
c12 = refl
