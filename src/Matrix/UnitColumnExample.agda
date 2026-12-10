{-# OPTIONS --safe --without-K #-}
-- Over ℤ, v = (3, −1) has the unit −1 at position 1 (u = −1). The matrix
-- C = [[1, 3], [0, −1]] has v as column 1 and is invertible over ℤ.
module Matrix.UnitColumnExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.UnitColumn ZP.+-*-commutativeRing
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Invertible; inverse)

v : Fin 2 → ℤ
v zero = + 3
v (suc _) = -[1+ 0 ]

entry : C v (suc zero) -[1+ 0 ] refl zero (suc zero) ≡ + 3
entry = refl

inverse-entry : inverse (invertible v (suc zero) -[1+ 0 ] refl) zero (suc zero) ≡ + 3
inverse-entry = refl
