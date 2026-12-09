{-# OPTIONS --safe --without-K #-}
-- The six 2-subsets of {0, 1, 2, 3} in rank order, and a round trip.
module Combinatorics.SubsetRankExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.SubsetRank

pattern 1b = true
pattern 0b = false

all-pairs : map (unrank 4 2) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) ≡
    (1b ∷ 1b ∷ 0b ∷ 0b ∷ []) ∷ (1b ∷ 0b ∷ 1b ∷ 0b ∷ []) ∷ (1b ∷ 0b ∷ 0b ∷ 1b ∷ [])
  ∷ (0b ∷ 1b ∷ 1b ∷ 0b ∷ []) ∷ (0b ∷ 1b ∷ 0b ∷ 1b ∷ []) ∷ (0b ∷ 0b ∷ 1b ∷ 1b ∷ []) ∷ []
all-pairs = refl

round-trip : rank (unrank 10 4 137) ≡ 137
round-trip = refl
