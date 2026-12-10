{-# OPTIONS --safe --without-K #-}
-- One-time pad on one bit: u uniform, key ρ uniform, observation u ⊕ ρ.
-- For the observation 1 the likelihood of each u is ½, so the joint
-- weight is ¼ for both inputs: the posterior is uniform (`pad`).
module Combinatorics.LikelihoodPosteriorExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; ½; _/_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational using (semiring)

xor : Fin 2 → Fin 2 → Fin 2
xor 0F y = y
xor 1F 0F = 1F
xor 1F 1F = 0F

open import Combinatorics.LikelihoodPosterior semiring (λ _ → ½) (λ _ → ½) xor 1F

pad₀ : joint 0F ≡ + 1 / 4
pad₀ = refl

pad₁ : joint 1F ≡ + 1 / 4
pad₁ = refl
