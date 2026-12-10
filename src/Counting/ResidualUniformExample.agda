{-# OPTIONS --safe --without-K #-}
-- N = 10 inputs, history "x < 8" (2 inputs excluded), event "x even":
-- 4 even inputs in the fibre, so the conditional mass 4/8 ≤ 4/(10 − 2).
module Counting.ResidualUniformExample where

open import Data.Nat.Base using (ℕ; _<ᵇ_; _≤_; _*_; _∸_; _%_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Bool.Base using (Bool; not; _∧_)
open import Data.Nat.Base using (_≡ᵇ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.KernelCount using (count)
open import Counting.ResidualUniform

fibre even : ℕ → Bool
fibre x = x <ᵇ 8
even x = (x % 2) ≡ᵇ 0

bound : count 10 (λ x → even x ∧ fibre x) * (10 ∸ 2) ≤ 4 * count 10 fibre
bound = posterior-bound 10 fibre even 4 2 ≤-refl ≤-refl
