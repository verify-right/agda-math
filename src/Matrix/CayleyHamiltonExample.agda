{-# OPTIONS --safe --without-K #-}
-- A = [[1, 2], [3, 4]] over ℤ: χ = X² − 5X − 2 (`characteristic`), and
-- χ(A) = A² − 5A − 2I = 0 (`cayley-hamilton`; also computed entrywise).
module Matrix.CayleyHamiltonExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties as ZP using (_≟_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

A : Fin 2 → Fin 2 → ℤ
A 0F 0F = + 1
A 0F 1F = + 2
A 1F 0F = + 3
A 1F 1F = + 4

open import Algebra.Polynomial.Base ZP.+-*-isCommutativeRing using (_≈ₚ_)
open import Algebra.Polynomial.Degree ZP.+-*-isCommutativeRing _≟_ using (_≈?_)
open import Matrix.Evaluation ZP.+-*-isCommutativeRing A using (ev; O)
open import Matrix.CayleyHamilton ZP.+-*-isCommutativeRing A

characteristic : χ ≈ₚ (-[1+ 1 ] ∷ -[1+ 4 ] ∷ + 1 ∷ [])
characteristic = from-yes (χ ≈? (-[1+ 1 ] ∷ -[1+ 4 ] ∷ + 1 ∷ []))

entry : ev χ 1F 0F ≡ + 0
entry = refl

theorem : ∀ i j → ev χ i j ≡ O i j
theorem = cayley-hamilton
