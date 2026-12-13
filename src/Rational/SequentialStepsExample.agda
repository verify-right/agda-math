{-# OPTIONS --safe --without-K #-}
-- One stage of `Rational.SequentialCouplingExample` as a `Steps` value:
-- half = (½, ½) on both sides, K(s) = (½, ½), L(s) = (¼, ¾). Each local
-- disagreement is ½, so the cost is Σ_s ½·½ = ½ and the diagonal initial
-- coupling gives SD ≤ 0 + ½ for the two-stage laws on Fin 4.
module Rational.SequentialStepsExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _/_; _≤_; _*_; _+_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational using (Weights; Matrix; I; sum)
open import Probability.Distance using (Coupling; joint; SD)
open import Rational.SequentialSteps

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

stage : Stage 2 2
stage = record
  { K = λ _ → k ; L = λ _ → l
  ; K-total = λ _ → refl ; L-total = λ _ → refl
  ; K-nonneg = λ _ _ → QP.nonNegative⁻¹ _
  ; L-nonneg = λ { _ 0F → QP.nonNegative⁻¹ _ ; _ 1F → QP.nonNegative⁻¹ _ }
  ; D = λ s → record
    { joint = λ t t′ → k t * l t′
    ; joint-nonneg = λ { 0F 0F → QP.nonNegative⁻¹ _ ; 0F 1F → QP.nonNegative⁻¹ _ ; 1F 0F → QP.nonNegative⁻¹ _ ; 1F 1F → QP.nonNegative⁻¹ _ }
    ; first-marginal = λ { 0F → refl ; 1F → refl }
    ; second-marginal = λ { 0F → refl ; 1F → refl } } }

S : Steps 2
S = next 2 stage done

total-cost : cost half S ≡ ½
total-cost = refl

bound : SD (evolveˡ half S) (evolveʳ half S) ≤ 0ℚ + ½
bound = QP.≤-trans (steps-bound C₀ S) (QP.≤-reflexive refl)
