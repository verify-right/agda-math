{-# OPTIONS --safe --without-K #-}
-- Merging the two points of p = (3/4, 1/4), q = (1/2, 1/2) into one output
-- gives D₂ = 0 ≤ 1/4 (`merged`), an instance of `contraction`.
module Algebra.ChiSquareKernelExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; ½; 0ℚ; 1ℚ; _/_; _≤_)
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Relation.Binary.PropositionalEquality using (refl)
open import Algebra.RationalOrder using (ordered; square-nonneg; cancel)
open import Algebra.ChiSquareKernel QP.+-*-commutativeRing ordered square-nonneg cancel

q t : Fin 2 → ℚ
q _ = ½
t 0F = + 3 / 2
t 1F = ½

K : Fin 2 → Fin 1 → ℚ
K _ _ = 1ℚ

merged : _
merged = contraction q t (λ _ → QP.nonNegative⁻¹ ½) refl refl K (λ _ _ → QP.nonNegative⁻¹ 1ℚ) (λ _ → refl) (λ _ → 1ℚ) (λ _ → refl)
