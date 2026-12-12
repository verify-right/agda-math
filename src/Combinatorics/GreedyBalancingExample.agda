{-# OPTIONS --safe --without-K #-}

-- Two bins, items 3, 1, 2, 2 (B = 3): loads 5 and 3, and
-- 2 · 5 ≤ 8 + 2 · 3.
module Combinatorics.GreedyBalancingExample where

open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.GreedyBalancing

first : greedy 1 (3 ∷ 1 ∷ 2 ∷ 2 ∷ []) zero ≡ 5
first = refl

second : greedy 1 (3 ∷ 1 ∷ 2 ∷ 2 ∷ []) (suc zero) ≡ 3
second = refl
