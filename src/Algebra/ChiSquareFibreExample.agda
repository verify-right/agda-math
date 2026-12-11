{-# OPTIONS --safe --without-K #-}
-- Uniform reference q = 1/4 on 2 × 2. Row densities s = (3/2, 1/2),
-- u₀ = (4/3, 2/3), u₁ = (1, 1), so t = (2, 1 ; 1/2, 1/2).
-- D₂(p‖q) = 3/8 = D₂(P‖Q) + fibre term = 1/4 + 1/8.
module Algebra.ChiSquareFibreExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _*_; _-_)
import Data.Rational.Properties as ℚP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Algebra.Bundles
open import Algebra.ChiSquareFibre ℚP.+-*-commutativeRing using (chain)
open import Algebra.Properties.Semiring.Sum (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) using (sum)

q : Fin 2 → Fin 2 → ℚ
q _ _ = + 1 / 4

s : Fin 2 → ℚ
s 0F = + 3 / 2
s 1F = + 1 / 2

u : Fin 2 → Fin 2 → ℚ
u 0F 0F = + 4 / 3
u 0F 1F = + 2 / 3
u 1F _ = 1ℚ

t : Fin 2 → Fin 2 → ℚ
t x h = s h * u h x

total marginal fibre : ℚ
total = sum (λ h → sum (λ x → q x h * (t x h * t x h))) - 1ℚ
marginal = sum (λ h → sum (λ x → q x h) * (s h * s h)) - 1ℚ
fibre = sum (λ h → (s h * s h) * sum (λ x → q x h * ((u h x - 1ℚ) * (u h x - 1ℚ))))

values : total ∷ marginal ∷ fibre ∷ [] ≡ + 3 / 8 ∷ + 1 / 4 ∷ + 1 / 8 ∷ []
values = refl

decomposition = chain q s u t (λ _ _ → refl) (λ { 0F → refl ; 1F → refl })
