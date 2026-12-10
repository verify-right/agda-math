{-# OPTIONS --safe --without-K #-}
-- q = 2 over ℕ: [3, 1] = [3, 2] = 7 (the lines and the planes of F₂³).
-- At X = 1, (1 + 1)(1 + 2)(1 + 4) = 30 = 1 + 7 + 2·7 + 2³·1.
-- At q = 1 the Gaussian binomials are the ordinary ones: [4, 2] = 6.
module Combinatorics.QBinomialExample where

import Data.Nat.Base as ℕ
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Combinatorics.QBinomial
module Two = Combinatorics.QBinomial NP.+-*-commutativeSemiring 2
module One = Combinatorics.QBinomial NP.+-*-commutativeSemiring 1

lines : Two.binom 3 1 ≡ 7
lines = refl

planes : Two.binom 3 2 ≡ 7
planes = refl

expansion : Two.expansion 3 1 ≡ 30
expansion = refl

theorem : Two.product 3 (λ l → 1 ℕ.+ 2 ℕ.^ l ℕ.* 1) ≡ 30
theorem = Two.q-binomial 3 1

ordinary : One.binom 4 2 ≡ 6
ordinary = refl
