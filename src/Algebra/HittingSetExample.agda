{-# OPTIONS --safe --without-K #-}
-- Two independent fair bits (four outcomes of weight 1/4), pᵢ = 1/2,
-- C = 1: the hitting-set condition holds with equality (`hitting`), and
-- with a = 2 the tail bound gives Pr[X ≥ 2]·4 ≤ (3/2)² (`two-hits`).
module Algebra.HittingSetExample where

open import Data.Rational.Base using (ℚ; ½; 1ℚ; 0ℚ)
import Data.Rational.Base
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Probability.Rational using (ordered)
open import Algebra.HittingSet QP.+-*-commutativeRing ordered

μ : Fin 4 → ℚ
μ _ = Data.Rational.Base._*_ ½ ½

X : Fin 4 → Fin 2 → Bool
X 0F _ = false
X 1F 0F = true
X 1F 1F = false
X 2F 0F = false
X 2F 1F = true
X 3F _ = true

hitting : Hitting μ (λ _ → QP.nonNegative⁻¹ _) X (λ _ → ½) 1ℚ
hitting (true ∷ true ∷ []) = QP.≤-refl
hitting (true ∷ false ∷ []) = QP.≤-refl
hitting (false ∷ true ∷ []) = QP.≤-refl
hitting (false ∷ false ∷ []) = QP.≤-refl

two-hits = tail-bound μ (λ _ → QP.nonNegative⁻¹ _) X (λ _ → ½) 1ℚ 1ℚ (QP.nonNegative⁻¹ 1ℚ) hitting 2
