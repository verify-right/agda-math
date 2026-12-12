{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃, A = [[1,1,0],[0,1,1]] has rank 2 and M = [[1,1]] gives
-- M·A = [[1,2,1]] of rank 1; `rank-product` certifies rank(M·A) ≤ rank A.
module LinearAlgebra.RankMonoExample where

open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Nat.Base using (_≤_)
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
open import LinearAlgebra.Factorization (CommutativeRing.isCommutativeRing 𝔽₃) Data.Fin.Properties._≟_ inverse using (comb)
open import LinearAlgebra.RankMono (CommutativeRing.isCommutativeRing 𝔽₃) inverse (λ ())

A : Fin 2 → Fin 3 → Fin 3
A 0F 0F = 1F
A 0F 1F = 1F
A 0F 2F = 0F
A 1F 0F = 0F
A 1F 1F = 1F
A 1F 2F = 1F

M : Fin 1 → Fin 2 → Fin 3
M _ _ = 1F

ranks : Solve.rank A ≡ 2 × Solve.rank (λ i j → comb (M i) A j) ≡ 1
ranks = refl , refl

bound : Solve.rank (λ i j → comb (M i) A j) ≤ Solve.rank A
bound = rank-product M A
