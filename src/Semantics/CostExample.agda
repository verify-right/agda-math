{-# OPTIONS --safe --without-K #-}

-- Incrementing each element with one tick: mapping over [1, 2, 3] costs
-- 3 and returns [2, 3, 4].
module Semantics.CostExample where

open import Data.List.Base using (_∷_; [])
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Semantics.Cost

step : ℕ → Cost ℕ
step x = tick (return (suc x))

run : mapM step (1 ∷ 2 ∷ 3 ∷ []) ≡ (3 , 2 ∷ 3 ∷ 4 ∷ [])
run = refl
