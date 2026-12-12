{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃, A = [[1,1,0],[0,1,1]] (rank 2) and B = [[1,2],[2,1]] (rank 1,
-- the second row is twice the first): A ⊗ B (4 × 6) has rank 2·1 = 2.
module LinearAlgebra.RankKroneckerExample where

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
open import LinearAlgebra.RankKronecker (CommutativeRing.isCommutativeRing 𝔽₃) inverse (λ ())

A : Fin 2 → Fin 3 → Fin 3
A 0F 0F = 1F
A 0F 1F = 1F
A 0F 2F = 0F
A 1F 0F = 0F
A 1F 1F = 1F
A 1F 2F = 1F

B : Fin 2 → Fin 2 → Fin 3
B 0F 0F = 1F
B 0F 1F = 2F
B 1F 0F = 2F
B 1F 1F = 1F

open import Matrix.Kronecker (CommutativeRing.commutativeSemiring 𝔽₃) using (_⊗_)

computed : Solve.rank (A ⊗ B) ≡ 2
computed = refl

theorem : Solve.rank (A ⊗ B) ≡ Solve.rank A Data.Nat.Base.* Solve.rank B
theorem = rank-kronecker A B
  where import Data.Nat.Base
