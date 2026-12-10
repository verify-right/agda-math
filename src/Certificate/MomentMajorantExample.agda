{-# OPTIONS --safe --without-K #-}
-- Two outcomes of weight 1/2; B holds on the first. With the single basis
-- function φ(t) = [t = 0] and certificate 1·[B] ≤ φ, the moment 1/2
-- (enclosed exactly) bounds Pr[B] ≤ 1/2 (`bound`).
module Certificate.MomentMajorantExample where

open import Data.Rational.Base using (ℚ; ½; 0ℚ; 1ℚ; _≤_)
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Algebra.RationalOrder using (ordered; total)
open import Certificate.MomentMajorant QP.+-*-commutativeRing ordered QP._≤?_ total

μ : Fin 2 → ℚ
μ _ = ½

B : Fin 2 → Bool
B 0F = true
B 1F = false

φ : Fin 1 → Fin 2 → ℚ
φ _ 0F = 1ℚ
φ _ 1F = 0ℚ

point : Pointwise μ (λ _ → QP.nonNegative⁻¹ ½) (λ t → t) B φ 1ℚ (λ _ → 1ℚ)
point 0F = QP.≤-refl
point 1F = QP.≤-refl

bound : _
bound = majorant-sound μ (λ _ → QP.nonNegative⁻¹ ½) (λ t → t) B φ 1ℚ (λ _ → 1ℚ) (λ _ → ½) (λ _ → ½) point
  (λ _ → QP.≤-refl , QP.≤-refl)
