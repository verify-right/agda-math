{-# OPTIONS --safe --without-K #-}
-- m = 4: overlaps 4, 3, 2, 1; E = 16 + 2(9 + 4 + 1) = 44 = (2·64 + 4)/3,
-- nontrivial part 44 − (2·16 − 4) = 16 = 2·4·3·2/3 (`four`).
module Combinatorics.IntervalEnergyExample where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.IntervalEnergy

shift-two : overlap-count 4 2 ≡ 2
shift-two = refl

four : energy-value 4 ≡ 44
four = refl
