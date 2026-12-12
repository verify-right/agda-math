{-# OPTIONS --safe --without-K #-}
-- q = 2, x = 5: 5² = [2,0] + [2,1]·(5 − 1) + [2,2]·(5 − 1)(5 − 2) = 1 + 3·4 + 12.
module Combinatorics.QNewtonExample where

open import Data.Integer.Base using (+_)
import Data.Integer.Base
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.QNewton +-*-commutativeRing (+ 2) using (up; newton)
open import Combinatorics.QBinomial Data.Integer.Properties.+-*-commutativeSemiring (+ 2) using (binom)
import Data.Integer.Properties

_ : up 2 (λ k → binom 2 k Data.Integer.Base.* newton k (+ 5)) ≡ + 25
_ = refl
  where import Data.Integer.Base
