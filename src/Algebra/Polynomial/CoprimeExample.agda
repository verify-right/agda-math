{-# OPTIONS --safe --without-K #-}
-- Bézout coefficients over ℤ/4: X and X − 1 (difference 1) and X and X − 3
-- (difference 3, with 3·3 = 1) are coprime although ℤ/4 is not a field;
-- X and X − 2 are not (2 is not a unit), and indeed 2X(X − 2) = 0.
module Algebra.Polynomial.CoprimeExample where

open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Relation.Binary.PropositionalEquality using (refl)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable using (from-yes)
open import Ring.FiniteTable

ℤ4 : CommutativeRing _ _
ℤ4 = ring (modular 3) (from-yes (laws? (modular 3)))

open CommutativeRing ℤ4 using (isCommutativeRing)
open import Algebra.Polynomial.Coprime isCommutativeRing

x-and-x-1 : Cop (lin 0F) (lin 1F)
x-and-x-1 = lin-cop 0F 1F 1F refl

x-and-x-3 : Cop (lin 0F) (lin 3F)
x-and-x-3 = lin-cop 0F 3F 3F refl

x²-and-x-1³ : Cop (pow (lin 0F) 2) (pow (lin 1F) 3)
x²-and-x-1³ = pow-cop 0F 1F 1F refl 2 3
