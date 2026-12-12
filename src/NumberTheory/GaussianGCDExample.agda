{-# OPTIONS --safe --without-K #-}

-- The algorithm returns gcd(5, 3 + i) = 1 + 2i = i(2 − i), where
-- 5 = (2 + i)(2 − i) and 3 + i = (1 + i)(2 − i).
module NumberTheory.GaussianGCDExample where

open import Data.Integer.Base using (+_; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.GaussianDivision using (module G)
open G using (_+√_)
open import NumberTheory.GaussianGCD

example : GCD.g (gcd (+ 5 +√ + 0) (+ 3 +√ + 1)) ≡ (+ 1 +√ + 2)
example = refl
