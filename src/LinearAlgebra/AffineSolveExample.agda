{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃: x + y = 1, 2x + 2y = 0 is inconsistent (the second row is twice
-- the first but 2·1 ≠ 0); x + y = 1, y + z = 2 is solvable and its
-- solution set has 3¹ elements (rank 2, nullity 1).
module LinearAlgebra.AffineSolveExample where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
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

open import LinearAlgebra.AffineSolve (CommutativeRing.isCommutativeRing 𝔽₃) Data.Fin.Properties._≟_ inverse (λ ())
open import LinearAlgebra.Elimination (CommutativeRing.isCommutativeRing 𝔽₃) Data.Fin.Properties._≟_ inverse using (module Solve)

solvable : ∀ {m n} (M : Fin m → Fin n → Fin 3) b → Bool
solvable M b with decide M b
... | inj₁ _ = true
... | inj₂ _ = false

M₁ : Fin 2 → Fin 2 → Fin 3
M₁ 0F _ = 1F
M₁ 1F _ = 2F

b₁ : Fin 2 → Fin 3
b₁ 0F = 1F
b₁ 1F = 0F

inconsistent : solvable M₁ b₁ ≡ false
inconsistent = refl

M₂ : Fin 2 → Fin 3 → Fin 3
M₂ 0F 0F = 1F
M₂ 0F 1F = 1F
M₂ 0F 2F = 0F
M₂ 1F 0F = 0F
M₂ 1F 1F = 1F
M₂ 1F 2F = 1F

b₂ : Fin 2 → Fin 3
b₂ 0F = 1F
b₂ 1F = 2F

consistent : solvable M₂ b₂ ≡ true
consistent = refl

one-parameter : Solve.nullity M₂ ≡ 1
one-parameter = refl
