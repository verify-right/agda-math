{-# OPTIONS --safe --without-K #-}
-- n = 5, w = 2: two given coordinates are both in X with probability
-- (2·1)/(5·4) = 1/10 ≤ (2/5)² = 4/25; cross-multiplied 50 ≤ 80 (`pair`).
module Combinatorics.SliceCorrelationExample where

open import Data.Nat.Base using (_≤_; s≤s; z≤n)
import Data.Nat.Base
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.SliceMoments using (ff)
open import Combinatorics.SliceCorrelation

values : ff 2 2 Data.Nat.Base.* ff 5 1 Data.Nat.Base.* ff 5 1 ≡ 50
values = refl

pair : ff 2 (1 Data.Nat.Base.+ 1) Data.Nat.Base.* ff 5 1 Data.Nat.Base.* ff 5 1 ≤ ff 5 (1 Data.Nat.Base.+ 1) Data.Nat.Base.* ff 2 1 Data.Nat.Base.* ff 2 1
pair = submultiplicative 5 2 1 1 (s≤s (s≤s z≤n))

-- n = 5, w = 2, s = 2: (2)_2·5² = 50 ≤ (5)_2·2² = 80.
bernoulli : ff 2 2 Data.Nat.Base.* 5 Data.Nat.Base.^ 2 ≤ ff 5 2 Data.Nat.Base.* 2 Data.Nat.Base.^ 2
bernoulli = bernoulli-domination 5 2 2 (s≤s (s≤s z≤n))
