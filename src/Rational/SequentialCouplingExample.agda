{-# OPTIONS --safe --without-K #-}
-- Two stages on Fin 2. Stage 0: p = q = (½, ½), coupled on the diagonal.
-- Stage 1: K(s) = (½, ½), L(s) = (¼, ¾), coupled independently, so each
-- local disagreement is δ(s) = ½·¾ + ½·¼ = ½. The glued coupling has
-- disagreement mass 0 + Σ_s ½·½ = ½ (`mass`).
module Rational.SequentialCouplingExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _/_; _≤_; _*_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational using (Weights; Matrix; I)
open import Probability.Distance using (Coupling)
open import Rational.SequentialCoupling

half : Weights 2
half _ = ½

k l : Weights 2
k _ = ½
l 0F = + 1 / 4
l 1F = + 3 / 4

C₀ : Coupling half half
C₀ = record
  { joint = λ s s′ → ½ * I s s′
  ; joint-nonneg = λ { 0F 0F → QP.nonNegative⁻¹ _ ; 0F 1F → QP.≤-refl ; 1F 0F → QP.≤-refl ; 1F 1F → QP.nonNegative⁻¹ _ }
  ; first-marginal = λ { 0F → refl ; 1F → refl }
  ; second-marginal = λ { 0F → refl ; 1F → refl } }

D : Fin 2 → Coupling k l
D s = record
  { joint = λ t t′ → k t * l t′
  ; joint-nonneg = λ { 0F 0F → QP.nonNegative⁻¹ _ ; 0F 1F → QP.nonNegative⁻¹ _ ; 1F 0F → QP.nonNegative⁻¹ _ ; 1F 1F → QP.nonNegative⁻¹ _ }
  ; first-marginal = λ { 0F → refl ; 1F → refl }
  ; second-marginal = λ { 0F → refl ; 1F → refl } }

mass : mismatch-mass {p = half} {q = half} {K = λ _ → k} {L = λ _ → l} C₀ D (λ _ → refl) (λ _ → refl)
  (λ { _ 0F → QP.nonNegative⁻¹ _ ; _ 1F → QP.nonNegative⁻¹ _ })
  (λ { _ 0F → QP.nonNegative⁻¹ _ ; _ 1F → QP.nonNegative⁻¹ _ }) ≡ ½
mass = refl
