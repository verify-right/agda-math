{-# OPTIONS --safe --without-K #-}

-- Divide 7 + 5i by 2 + i (norm 5): (7 + 5i)(2 − i) = 19 + 3i, which
-- rounds to q = 4 + i, leaving r = −i with N(r) = 1.
module NumberTheory.GaussianDivisionExample where

open import Data.Integer.Base using (+_; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.GaussianDivision
open G using (_+√_; norm)

open Division (+ 7 +√ + 5) (+ 2 +√ + 1) 4 refl

quotient-value : quotient ≡ (+ 4 +√ + 1)
quotient-value = refl

remainder-value : remainder ≡ (+ 0 +√ - + 1)
remainder-value = refl

remainder-norm : norm remainder ≡ + 1
remainder-norm = refl
