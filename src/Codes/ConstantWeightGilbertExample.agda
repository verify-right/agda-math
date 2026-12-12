{-# OPTIONS --safe --without-K #-}
-- Weight-2 words of length 4: C(4, 2) = 6 words. A ball of radius 2 in the
-- layer has at most 1 + C(2,1)·C(2,1) = 5 words, so the greedy code at
-- distance ≥ 4 has at least 2 words. Weight-2 words at distance 4 have
-- disjoint supports, so 2 is also the maximum, and the bound is tight here.
module Codes.ConstantWeightGilbertExample where

open import Data.List.Base using (length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.ConstantWeightGilbert

_ : length (layer 4 2) ≡ 6
_ = refl

_ : cw-vol 4 2 1 ≡ 5
_ = refl

_ : length (code {4} 2 1) ≡ 2
_ = refl
