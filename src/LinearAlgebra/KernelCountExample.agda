{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃: H = [[1, 1, 0], [0, 1, 1]] has rank 2, so its kernel has
-- 3¹ = 3 elements (multiples of (1, 2, 1)); G = [[1, 2, 0], [2, 1, 0]]
-- has rank 1 (second row = 2 · first), so its kernel has 3² = 9.
module LinearAlgebra.KernelCountExample where

open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
import Data.Nat.Base
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Product.Base using (∃; _×_; _,_)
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

open import LinearAlgebra.Elimination (CommutativeRing.isCommutativeRing 𝔽₃) Data.Fin.Properties._≟_ inverse
  using (Matrix; module Solve)
open import LinearAlgebra.KernelCount (CommutativeRing.isCommutativeRing 𝔽₃) inverse

H G : Matrix 2 3
H 0F 0F = 1F
H 0F 1F = 1F
H 0F 2F = 0F
H 1F 0F = 0F
H 1F 1F = 1F
H 1F 2F = 1F
G 0F 0F = 1F
G 0F 1F = 2F
G 0F 2F = 0F
G 1F 0F = 2F
G 1F 1F = 1F
G 1F 2F = 0F

ranks : Solve.rank H ≡ 2 × Solve.rank G ≡ 1
ranks = refl , refl

counted : # (kernel? H) ≡ 3 × # (kernel? G) ≡ 9
counted = refl , refl

theorem : # (kernel? H) ≡ 3 Data.Nat.Base.^ Solve.nullity H
theorem = kernel-count H
