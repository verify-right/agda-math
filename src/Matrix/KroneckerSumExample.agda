{-# OPTIONS --safe --without-K #-}
-- Over ℕ, N = M = [[0,1],[0,0]] satisfy N² = M² = 0. The 4 × 4 Kronecker
-- sum K = N ⊗ I + I ⊗ M has K³ = 0 by `nilpotent` (a = b = 2, exponent
-- a + b − 1 = 3), while K² = 2·(N ⊗ M) ≠ 0: its entry at row 0, column 3
-- is 2. So the exponent a + b − 1 is attained here.
module Matrix.KroneckerSumExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Kronecker +-*-commutativeSemiring using (Matrix; _≋_; O)
open import Matrix.KroneckerSum +-*-commutativeSemiring
open Power using (_^_)

N : Matrix 2 2
N 0F 1F = 1
N _ _ = 0

square : _^_ 2 N 2 ≋ O
square 0F 0F = refl
square 0F 1F = refl
square 1F 0F = refl
square 1F 1F = refl

K : Matrix 4 4
K = N ⊕ N

cube : _^_ 4 K 3 ≋ O
cube = nilpotent {j = 1} {k = 1} N N square square

K²-corner : _^_ 4 K 2 0F 3F ≡ 2
K²-corner = refl
