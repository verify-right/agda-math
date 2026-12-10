{-# OPTIONS --safe --without-K #-}
-- Over ℤ, words over Fin 3: ε(0,1,2) = 1, ε(1,0,2) = −1 (one exchange),
-- ε(2,0,1) = 1 (a 3-cycle), ε(0,2,0) = 0 (repeated letter), and insertion
-- sort takes (2,0,1) to (0,1,2).
module Matrix.Determinant.SignExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Determinant.Sign +-*-commutativeRing

0F 1F 2F : Fin 3
0F = zero
1F = suc zero
2F = suc (suc zero)

identity : ε (0F ∷ 1F ∷ 2F ∷ []) ≡ + 1
identity = refl

exchange : ε (1F ∷ 0F ∷ 2F ∷ []) ≡ -[1+ 0 ]
exchange = refl

cycle : ε (2F ∷ 0F ∷ 1F ∷ []) ≡ + 1
cycle = refl

repeated : ε (0F ∷ 2F ∷ 0F ∷ []) ≡ + 0
repeated = refl

sorted : sort (2F ∷ 0F ∷ 1F ∷ []) ≡ 0F ∷ 1F ∷ 2F ∷ []
sorted = refl
