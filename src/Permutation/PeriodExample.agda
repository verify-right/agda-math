{-# OPTIONS --safe --without-K #-}
-- The exponent action r ↦ 2r mod 7 on residues mod 2³ − 1 (Frobenius of
-- F₈ acting on exponents of a generator): 1 ↦ 2 ↦ 4 ↦ 1 has period 3, and
-- 0 has period 1. Since σ⁶(1) = 1, the period 3 divides 6.
module Permutation.PeriodExample where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Nat.DivMod using (_%_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Permutation.Period

σ : ℕ → ℕ
σ r = (2 * r) % 7

orbit-one : Period σ _≟_ 1
orbit-one = period σ _≟_ 1 2 refl

three : Period.p orbit-one ≡ 3
three = refl

zero-fixed : Period.p (period σ _≟_ 0 2 refl) ≡ 1
zero-fixed = refl

three-divides-six : 3 ∣ 6
three-divides-six = fixed⇒divides σ _≟_ 1 orbit-one 6 refl
