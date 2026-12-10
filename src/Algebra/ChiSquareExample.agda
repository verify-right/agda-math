{-# OPTIONS --safe --without-K #-}
-- p = (3/4, 1/4) against q = (1/2, 1/2), density t = (3/2, 1/2):
-- D₂ = 1/4 (`d₂`). For the event {0}, (P − Q)² = 1/16 = D₂·Q(1 − Q), so
-- `event` is tight here (`tight`).
module Algebra.ChiSquareExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; ½; 0ℚ; 1ℚ; _/_; _*_; _-_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Rational.Properties as QP
open import Algebra.RationalOrder using (ordered; square-nonneg)
open import Algebra.ChiSquare QP.+-*-commutativeRing ordered square-nonneg

q t f : Fin 2 → ℚ
q _ = ½
t 0F = + 3 / 2
t 1F = ½
f 0F = 1ℚ
f 1F = 0ℚ

d₂ : D₂ q t (λ _ → QP.nonNegative⁻¹ ½) refl refl ≡ + 1 / 4
d₂ = refl

tight : (+ 3 / 4 - ½) * (+ 3 / 4 - ½) ≡ (+ 1 / 4) * (½ * (1ℚ - ½))
tight = refl
