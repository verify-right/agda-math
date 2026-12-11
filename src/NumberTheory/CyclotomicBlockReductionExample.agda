{-# OPTIONS --safe --without-K #-}
-- p = 3, blocks (x₀, x₁, x₂) = (5, 2, 7) at t = 10:
--   725 = 5 + 2·10 + 7·100 = (5 − 7) + (2 − 7)·10 + 7·(1 + 10 + 100) = −52 + 777.
-- In ℤ[X] with t = X this is 5 + 2X + 7X² ≡ −2 − 5X modulo Φ₃.
module NumberTheory.CyclotomicBlockReductionExample where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.CyclotomicBlockReduction +-*-commutativeRing
open import NumberTheory.GeometricSum +-*-commutativeRing using (geom)
open import Algebra.RangeSum (Data.Integer.Properties.+-*-semiring) using (sum)
open import Algebra.Properties.Semiring.Exp (Data.Integer.Properties.+-*-semiring) using (_^_)
import Data.Integer.Properties
open import Data.Integer.Base using (_*_; _-_)

x : ℕ → ℤ
x 0 = + 5
x 1 = + 2
x _ = + 7

reduced : sum 2 (λ i → (+ 10) ^ i * (x i - x 2)) ≡ -[1+ 51 ]
reduced = refl

quotient : geom (+ 10) 3 ≡ + 111
quotient = refl

whole : sum 3 (λ i → (+ 10) ^ i * x i) ≡ + 725
whole = refl

-- The theorem at this instance: 725 ≈ −52 + 7·111.
identity = top-reduction 2 (+ 10) x
