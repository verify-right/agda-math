{-# OPTIONS --safe --without-K #-}

-- Two replicas: A increments twice, B once.  Merging their states in
-- either order gives the counter value 3.
module Distributed.GCounterExample where

open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Distributed.GCounter 2

start = λ (_ : Data.Fin.Base.Fin 2) → 0
  where import Data.Fin.Base
a = increment zero (increment zero start)
b = increment (suc zero) start

merged-ab : value (⋁ (a ∷ b ∷ [])) ≡ 3
merged-ab = refl

merged-ba : value (⋁ (b ∷ a ∷ [])) ≡ 3
merged-ba = refl
