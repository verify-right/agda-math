{-# OPTIONS --safe --without-K #-}
-- At q = 2: [5, 2] = [5, 3] = 155, and [5, 3] = 2^(4−2)·[4, 2] + [4, 3]
-- = 4·35 + 15.
module Combinatorics.QBinomialSymmetryExample where

import Data.Nat.Properties as ℕP
open import Data.Nat.Base using (_*_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.QBinomial ℕP.+-*-commutativeSemiring 2 using (binom)
open import Combinatorics.QBinomialSymmetry ℕP.+-*-commutativeSemiring 2

values : binom 5 2 ≡ 155
values = refl

mirror : binom 5 2 ≡ binom 5 3
mirror = symmetric 5 2 (Data.Nat.Base.s≤s (Data.Nat.Base.s≤s Data.Nat.Base.z≤n))
  where import Data.Nat.Base

second-rule : binom 5 3 ≡ 4 * binom 4 2 + binom 4 3
second-rule = pascal′ 4 2
