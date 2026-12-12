{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃, A = [[1,1,0],[0,1,1]] maps F³ onto F² (|im A| = 3², computed),
-- and B = [[1,0],[2,0],[1,1]] has rank 2 with (1,2,1) = ker A in its
-- image, so AB = [[0,0],[0,1]] has rank 1: Sylvester's bound
-- 2 + 2 ≤ 3 + 1 is attained.
module LinearAlgebra.ImageCountExample where

open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Nat.Base using (_+_; _≤_)
open import Data.Product.Base using (∃; _,_; _×_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₃ : CommutativeRing _ _
𝔽₃ = ring (modular 2) (from-yes (laws? (modular 2)))

open CommutativeRing 𝔽₃ using (_*_)

inverse : ∀ y → ¬ y ≡ 0F → ∃ λ z → y * z ≡ 1F
inverse 0F ne = ⊥-elim (ne refl)
inverse 1F _ = 1F , refl
inverse 2F _ = 2F , refl

open import LinearAlgebra.Elimination (CommutativeRing.isCommutativeRing 𝔽₃) Data.Fin.Properties._≟_ inverse using (module Solve)
open import LinearAlgebra.ImageCount (CommutativeRing.isCommutativeRing 𝔽₃) inverse (λ ())

A : Fin 2 → Fin 3 → Fin 3
A 0F 0F = 1F
A 0F 1F = 1F
A 0F 2F = 0F
A 1F 0F = 0F
A 1F 1F = 1F
A 1F 2F = 1F

B : Fin 3 → Fin 2 → Fin 3
B 0F 0F = 1F
B 1F 0F = 2F
B 2F 0F = 1F
B 2F 1F = 1F
B _ _ = 0F

image-size : Fibres.image A ≡ 9
image-size = refl

ranks : Solve.rank A ≡ 2 × Solve.rank B ≡ 2 × Solve.rank (A ∙ B) ≡ 1
ranks = refl , refl , refl

attained : Solve.rank A + Solve.rank B ≤ 3 + Solve.rank (A ∙ B)
attained = Product.sylvester A B
