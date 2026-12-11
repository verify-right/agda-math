{-# OPTIONS --safe --without-K #-}
-- Flooring to multiples of 1/4: 3/10 ↦ 1/4 and 7/10 ↦ 1/2. The loss on
-- these two coefficients is 1/20 + 1/5 = 1/4 ≤ 2·(1/4), the bound of
-- `floor-rounding 2`.
module Rational.FloorRoundingExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _≤_)
import Data.Rational.Properties as QP
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

open import Rational.FloorRounding (+ 1 / 4) (+ 4 / 1)
  (toWitness {a? = 0ℚ QP.≤? + 1 / 4} _) (toWitness {a? = 0ℚ QP.≤? + 4 / 1} _) refl

x : ℕ → ℚ
x 0 = + 3 / 10
x 1 = + 7 / 10
x _ = 0ℚ

rounded : _≡_ {A = ℚ × ℚ} (ρ x 0 , ρ x 1) (+ 1 / 4 , + 1 / 2)
rounded = refl
