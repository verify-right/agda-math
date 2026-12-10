{-# OPTIONS --safe --without-K #-}
-- History z ∈ {0, 1} with weights 2, 3; u ∈ Fin 3; τ₁ swaps 0 and 1.
-- With f(z, u) = [u = 0]·(z + 1), both sides equal 2·1 + 3·2 = 8.
module Combinatorics.FibreReindexingExample where

import Data.Nat.Properties as ℕP
open import Data.Nat.Base using (ℕ; suc; _*_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Permutation using (Permutation′; id; transpose)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.FibreReindexing ℕP.+-*-commutativeSemiring

w : Fin 2 → ℕ
w zero = 2
w (suc _) = 3

τ : Fin 2 → Permutation′ 3
τ zero = id
τ (suc _) = transpose zero (suc zero)

f : Fin 2 → Fin 3 → ℕ
f z zero = suc (toℕ z)
f z (suc _) = 0

open import Data.Fin.Permutation using (_⟨$⟩ʳ_)
open import Algebra.Properties.Semiring.Sum ℕP.+-*-semiring using (sum)


reindexed : sum (λ z → w z * sum (λ u → f z (τ z ⟨$⟩ʳ u))) ≡ 8
reindexed = refl

same : sum (λ z → w z * sum (λ u → f z (τ z ⟨$⟩ʳ u))) ≡ sum (λ z → w z * sum (λ u → f z u))
same = reindex w τ f
