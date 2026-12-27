{-# OPTIONS --safe --without-K #-}
-- A = (1 2) and B = (3 4)ᵀ over ℤ: AB = (11) is 1×1 while BA is 2×2, and
-- tr((AB)²) = tr((BA)²) = 121.
module Matrix.TracePowerExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Base (Data.Integer.Properties.+-*-semiring) using (Matrix; _·_)
open import Matrix.Trace (CommutativeRing.commutativeSemiring +-*-commutativeRing) using (tr)
open import Matrix.TracePower +-*-commutativeRing using (pow)

matrix : ∀ {m n} → Vec (Vec ℤ n) m → Matrix m n
matrix rows i j = lookup (lookup rows i) j

A : Matrix 1 2
A = matrix ((+ 1 ∷ + 2 ∷ []) ∷ [])

B : Matrix 2 1
B = matrix ((+ 3 ∷ []) ∷ (+ 4 ∷ []) ∷ [])

small : tr (pow 2 (A · B)) ≡ + 121
small = refl

large : tr (pow 2 (B · A)) ≡ + 121
large = refl
