{-# OPTIONS --safe --without-K #-}
-- S = {0,1,2,3}, T = {2,3} in Fin 5: |S∩T| = 2, so
-- ‖U_S − U_T‖₁ = 2 − 2·2/4 = 1.
module Rational.UniformDistanceExample where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F)
open import Data.Rational.Base using (0ℚ; 1ℚ; ½; _*_)
open import Data.Rational.Properties using (_≤?_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational using (indicator)
open import Probability.Distance using (distance)
open import Rational.UniformDistance

S T : Fin 5 → Bool
S 4F = false
S _ = true
T 2F = true
T 3F = true
T _ = false

direct : distance (λ i → (½ * ½) * indicator (S i)) (λ i → ½ * indicator (T i)) ≡ 1ℚ
direct = refl

by-theorem = uniform-distance S T (½ * ½) ½ (from-yes (0ℚ ≤? ½ * ½)) (from-yes ((½ * ½) ≤? ½)) refl refl
