{-# OPTIONS --safe --without-K #-}
-- W = 3, Q = 2, t = 1, r = 2: (3)_1·(4)_2 = 36 = 6 + 24 + 6 (`small`).
module Combinatorics.IntersectionTransformExample where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (choose; upto)
open import Probability.SliceMoments using (ff)
open import Combinatorics.IntersectionTransform
open import Data.Nat.Base using (_*_; _+_; _∸_)

small : upto (λ j → choose 2 j * (ff 3 (1 + (2 ∸ j)) * ff 2 j)) 2 ≡ 36
small = refl

same : ff 3 1 * ff ((3 ∸ 1) + 2) 2 ≡ upto (λ j → choose 2 j * (ff 3 (1 + (2 ∸ j)) * ff 2 j)) 2
same = transform 3 2 1 2
