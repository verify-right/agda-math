{-# OPTIONS --safe --without-K #-}
-- At q = 2 and m = 3: [3, k]₂ = 1, 7, 7, 1, and
-- 1 − 7 + 2·7 − 8·1 = 0.
module Combinatorics.QBinomialAlternatingExample where

open import Data.Integer.Base using (+_; 0ℤ)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.QBinomialAlternating ℤP.+-*-commutativeRing (+ 2)

value : alternating 3 ≡ 0ℤ
value = refl

theorem : alternating 3 ≡ 0ℤ
theorem = alternating-suc 2
