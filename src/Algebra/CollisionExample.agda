{-# OPTIONS --safe --without-K #-}
-- LeanSig-style: N = 7 reduced mod m = 3, accepting residues A = {0, 1}.
-- Fibre sizes c = (3, 2), total T = 5, accepted law (3/5, 2/5): collision
-- 13/25 (`lean-collision`) and maximum 3/5. A 2×2 joint law: the best
-- guess picks the larger entry of each row (`guess`).
module Algebra.CollisionExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_)
import Data.Rational.Base
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Rational.Properties as QP
open import Algebra.RationalOrder using (ordered; square-nonneg; total)
open import Algebra.Collision QP.+-*-commutativeRing ordered square-nonneg

lean : Fin 2 → ℚ
lean 0F = + 3 / 5
lean 1F = + 2 / 5

lean-collision : collision lean ≡ + 13 / 25
lean-collision = refl

-- J(x, h): rows h = 0: (1/8, 3/8), h = 1: (2/8, 2/8).
J : Fin 2 → Fin 2 → ℚ
J 0F 0F = + 1 / 8
J 1F 0F = + 3 / 8
J 0F 1F = + 2 / 8
J 1F 1F = + 2 / 8

nonneg : ∀ x h → Data.Rational.Base._≤_ (+ 0 / 1) (J x h)
nonneg 0F 0F = QP.nonNegative⁻¹ _
nonneg 1F 0F = QP.nonNegative⁻¹ _
nonneg 0F 1F = QP.nonNegative⁻¹ _
nonneg 1F 1F = QP.nonNegative⁻¹ _

open Best total

guess : Guess.success J nonneg (best J nonneg) ≡ + 5 / 8
guess = refl
