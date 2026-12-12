{-# OPTIONS --safe --without-K #-}

-- N = 7, R = 16, N′ = 9 (7 · 9 + 1 = 4 · 16).  For T = 50: m = 2 and
-- t = (50 + 14) / 16 = 4, and 4 · 16 = 64 ≡ 50 (mod 7).
module Arithmetic.MontgomeryExample where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Nat.Base using (nonZero)
open import Arithmetic.Montgomery 7 16 9 4 {{nonZero}} {{nonZero}} refl

reduced : redc 50 ≡ 4
reduced = refl
