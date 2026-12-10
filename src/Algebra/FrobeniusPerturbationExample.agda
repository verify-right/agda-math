{-# OPTIONS --safe --without-K #-}
-- A = (1, 0), E = (0, 1/2), trace weights (1, 1), c = 1, B = 1/2, M = 2:
-- the bound gives c·tr G − ‖G‖² − B(c + 2M + B) = −5/2 ≤ c·tr A − ‖A‖² = 0.
module Algebra.FrobeniusPerturbationExample where

open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _≤_)
import Data.Rational.Properties as QP
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (_/_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Nullary.Decidable using (from-yes)
open import Algebra.RationalOrder using (ordered; square-nonneg)
open import Algebra.RationalSquareReflect using (reflect)
open import Algebra.FrobeniusPerturbation QP.+-*-commutativeRing ordered square-nonneg QP.≤-total reflect

w A E : Fin 2 → ℚ
w _ = 1ℚ
A zero = 1ℚ
A (suc _) = 0ℚ
E zero = 0ℚ
E (suc _) = ½

bound : _ ≤ _
bound = perturb w A E 1ℚ ½ (+ 2 / 1) (from-yes (0ℚ QP.≤? 1ℚ)) (from-yes (0ℚ QP.≤? ½)) (from-yes (0ℚ QP.≤? + 2 / 1))
  (from-yes (tr w A E E QP.≤? ½)) (from-yes (‖_‖² w A E E QP.≤? Data.Rational.Base._*_ ½ ½)) (from-yes (‖_‖² w A E (G w A E) QP.≤? Data.Rational.Base._*_ (+ 2 / 1) (+ 2 / 1)))
  where import Data.Rational.Base
