{-# OPTIONS --safe --without-K #-}
-- Over ℤ: det of A = [[2, 1, 0], [1, 3, 1], [0, 1, 4]] is 18, det of
-- B = [[1, 2, 0], [0, 1, 0], [3, 0, 1]] is 1, and det(AB) = 18 both by
-- evaluation and by `det-mul`. A matrix with two equal rows has det 0.
module Matrix.DeterminantExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _*_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Determinant +-*-commutativeRing

from : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Matrix 3 3
from a b c d e f g h i zero zero = a
from a b c d e f g h i zero (suc zero) = b
from a b c d e f g h i zero (suc (suc zero)) = c
from a b c d e f g h i (suc zero) zero = d
from a b c d e f g h i (suc zero) (suc zero) = e
from a b c d e f g h i (suc zero) (suc (suc zero)) = f
from a b c d e f g h i (suc (suc zero)) zero = g
from a b c d e f g h i (suc (suc zero)) (suc zero) = h
from a b c d e f g h i (suc (suc zero)) (suc (suc zero)) = i

A B C : Matrix 3 3
A = from (+ 2) (+ 1) (+ 0) (+ 1) (+ 3) (+ 1) (+ 0) (+ 1) (+ 4)
B = from (+ 1) (+ 2) (+ 0) (+ 0) (+ 1) (+ 0) (+ 3) (+ 0) (+ 1)
C = from (+ 1) (+ 2) (+ 3) (+ 1) (+ 2) (+ 3) (+ 5) (+ 7) (+ 9)

det-A : det A ≡ + 18
det-A = refl

det-B : det B ≡ + 1
det-B = refl

det-AB : det (A · B) ≡ + 18
det-AB = refl

multiplicative : det (A · B) ≡ det A * det B
multiplicative = det-mul A B

repeated : det C ≡ + 0
repeated = refl
