{-# OPTIONS --safe --without-K #-}
-- π = (2, 0, 1) and σ = (0, 1, 2) (as value lists) are at Chebyshev
-- distance 2: position 0 moves from 0 to 2.
module Permutation.ChebyshevExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Permutation.Chebyshev

π σ : Fin 3 → ℕ
π zero = 2
π (suc zero) = 0
π (suc (suc zero)) = 1
σ zero = 0
σ (suc zero) = 1
σ (suc (suc zero)) = 2

distance : dist π σ ≡ 2
distance = refl
