{-# OPTIONS --safe --without-K #-}
-- b₀ = (1, 0), b₁ = (1, 1): b*₁ = (0, 1). The vector v = −b₀ + b₁ = (0, 1)
-- has last nonzero coefficient c₁ = 1, so ‖b*₁‖² = 1 ≤ ‖v‖² = 1.
module Lattice.ShortestVectorExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_)
open import Data.Rational.Properties using (≤-refl)
open import Relation.Binary.PropositionalEquality using (refl)
open import Data.Product.Base using (_,_)
open import Lattice.ShortestVector

b : Fin 2 → Fin 2 → ℚ
b zero zero = 1ℚ
b zero (suc zero) = 0ℚ
b (suc zero) _ = 1ℚ

c : Fin 2 → ℚ
c zero = - 1ℚ
c (suc zero) = 1ℚ

bound = lower-bound b c (suc zero) ≤-refl (λ { zero () ; (suc zero) (Data.Nat.Base.s≤s ()) })
  where import Data.Nat.Base

-- Integer coefficients (−1, 1): the last nonzero one is found automatically.
integer-bound = integer-lower-bound b (λ { zero → Data.Integer.Base.-1ℤ ; (suc zero) → Data.Integer.Base.1ℤ }) (zero , λ ())
  where import Data.Integer.Base
