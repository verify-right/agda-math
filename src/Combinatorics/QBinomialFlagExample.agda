{-# OPTIONS --safe --without-K #-}
-- At q = 2: [5, 3]·[3, 1] = 155·7 = 1085 = [5, 1]·[4, 2] = 31·35, the number
-- of flags (line ⊂ 3-space) in F₂⁵.
module Combinatorics.QBinomialFlagExample where

import Data.Nat.Properties as ℕP
open import Data.Nat.Base using (_*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.QBinomial ℕP.+-*-commutativeSemiring 2 using (binom)
open import Combinatorics.QBinomialFlag ℕP.+-*-commutativeSemiring 2

value : binom 5 3 * binom 3 1 ≡ 1085
value = refl

theorem : binom 5 3 * binom 3 1 ≡ binom 5 1 * binom 4 2
theorem = flag 1 2 2
