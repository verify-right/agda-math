{-# OPTIONS --safe --without-K #-}
-- Costs (1, 3) with weights (1/2, 1/2), so the mean cost is 2 and
-- Σp² = 1/2 = μ. With a = 3, h = (2, 0) and S = 4:
--   L = 1 is certified (μS = 2 ≤ (3 − 1)² = 4), giving 1 ≤ 2;
--   L = 2 is not (μS = 2 > (3 − 2)² = 1);
--   b = 1/2 gives 2b(a − mean) = 1 ≤ μ + b²S = 3/2.
module Algebra.OptimizationCertificateExample where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _/_; _≤_; _+_; _*_; _-_)
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes; from-no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.RationalOrder using (ordered; square-nonneg)
open import Algebra.RationalSquareReflect using (reflect)
open import Algebra.OptimizationCertificate QP.+-*-commutativeRing ordered square-nonneg

p cost h : Fin 2 → ℚ
p _ = ½
cost zero = + 1 / 1
cost (suc zero) = + 3 / 1
h zero = + 2 / 1
h (suc zero) = 0ℚ

a μ : ℚ
a = + 3 / 1
μ = ½

module C = Certified p cost h a (λ { zero → from-yes (0ℚ QP.≤? ½) ; (suc zero) → from-yes (0ℚ QP.≤? ½) }) refl
  (λ { zero → from-yes (0ℚ QP.≤? h zero) ; (suc zero) → QP.≤-refl })
  (λ { zero → from-yes (a - cost zero QP.≤? h zero) ; (suc zero) → from-yes (a - cost (suc zero) QP.≤? h (suc zero)) })

collision : ℚ
collision = ½ * ½ + (½ * ½ + 0ℚ)

mean-value : C.mean ≡ + 2 / 1
mean-value = refl

accepted : + 1 / 1 ≤ C.mean
accepted = C.Threshold.threshold reflect μ (+ 1 / 1) (from-yes (collision QP.≤? μ)) (from-yes (+ 1 / 1 QP.≤? a)) (from-yes (μ * C.S QP.≤? (a - + 1 / 1) * (a - + 1 / 1)))

rejected : ¬ (μ * C.S ≤ (a - + 2 / 1) * (a - + 2 / 1))
rejected = from-no (μ * C.S QP.≤? (a - + 2 / 1) * (a - + 2 / 1))

tangent-bound : (½ + ½) * (a - C.mean) ≤ μ + ½ * ½ * C.S
tangent-bound = C.tangent μ ½ (from-yes (collision QP.≤? μ)) (from-yes (0ℚ QP.≤? ½))
