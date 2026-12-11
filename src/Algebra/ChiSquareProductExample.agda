{-# OPTIONS --safe --without-K #-}
-- q = (1/2, 1/2), t = (3/2, 1/2): 1 + D₂ = 5/4 for one factor and
-- 25/16 for the product of two copies.
module Algebra.ChiSquareProductExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_; _*_)
import Data.Rational.Properties as ℚP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Algebra.Bundles
open import Algebra.Properties.Semiring.Sum (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) using (sum)
open import Algebra.ChiSquareProduct ℚP.+-*-commutativeRing

q t : Fin 2 → ℚ
q _ = + 1 / 2
t 0F = + 3 / 2
t 1F = + 1 / 2

product-moment : sum (λ a → sum (λ b → (q a * q b) * ((t a * t b) * (t a * t b)))) ≡ + 25 / 16
product-moment = refl

law = moment-product q t q t
