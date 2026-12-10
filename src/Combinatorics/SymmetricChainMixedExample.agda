{-# OPTIONS --safe --without-K #-}
-- Words x₀ ∈ {0, 1}, x₁ ∈ {0, 1, 2} (radices 2 and 3; layer sizes
-- 1, 2, 2, 1 for digit sums 0–3). The decomposition has two chains, of
-- lengths 4 and 2, starting at digit sums 0 and 1: 2·0 + 4 = 2·1 + 2 = 4 = 3 + 1.
module Combinatorics.SymmetricChainMixedExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.SymmetricChainMixed

D = scd (1 ∷ 2 ∷ [])

chains : SCD.k D ≡ 2
chains = refl

lengths : SCD.len D 0F ≡ 4
lengths = refl

lengths′ : SCD.len D 1F ≡ 2
lengths′ = refl

starts : SCD.start D 1F ≡ 1
starts = refl

-- Middle digit sum 1 (2·1 ≤ 3 ≤ 3): antichains have at most C(1) = 2 elements.
open import Data.Nat.Base using (s≤s; z≤n)
open import Combinatorics.MixedComposition using (C)
open import Data.List.Base using (map)
open import Data.Nat.Base using (suc)

middle-size : C (map suc (1 ∷ 2 ∷ [])) 1 ≡ 2
middle-size = refl

open Middle (1 ∷ 2 ∷ []) 1 (s≤s (s≤s z≤n)) (s≤s (s≤s (s≤s z≤n))) using (maximum)
