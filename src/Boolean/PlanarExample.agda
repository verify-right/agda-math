{-# OPTIONS --safe --without-K #-}
-- Over ℚ with a = 1 and u = 1/2: D₁(x²)(x) = 2x + 1, and the equation
-- 2x + 1 = 7 is solved by x = 3. Over the two-element field (xor, ∧) the
-- derivative of the identity in direction true agrees at false and true.
module Boolean.PlanarExample where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_; 1ℚ; _+_; _*_)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import Boolean.Planar
module Q = Boolean.Planar +-*-commutativeRing
open Q.Square 1ℚ (+ 1 / 2) refl

solution : solve-for (+ 7 / 1) ≡ + 3 / 1
solution = refl

check : Q.D 1ℚ Q.square (+ 3 / 1) ≡ + 7 / 1
check = refl

module B = Boolean.Planar xor-∧-commutativeRing

collision : B.D true (λ x → x) false ≡ B.D true (λ x → x) true
collision = refl
