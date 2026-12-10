{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃ with C = [1 1] and A = [1 0]: ker C is spanned by (1, −1) and
-- A·(1, −1) = 1. It lies in im [1] (`full`) but not in im [0] (`zero`).
module LinearAlgebra.ImageInclusionExample where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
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

open import LinearAlgebra.ImageInclusion (CommutativeRing.isCommutativeRing 𝔽₃) inverse (λ ())

isInj₁ : ∀ {a b} {X : Set a} {Y : Set b} → X ⊎ Y → Bool
isInj₁ (inj₁ _) = true
isInj₁ (inj₂ _) = false

included : ∀ {r d p m} (C : Fin r → Fin d → Fin 3) (A : Fin p → Fin d → Fin 3) (B : Fin p → Fin m → Fin 3) → Bool
included C A B = isInj₁ (included? C A B)

C A : Fin 1 → Fin 2 → Fin 3
C _ _ = 1F
A _ 0F = 1F
A _ 1F = 0F

full : included C A (λ _ (_ : Fin 1) → 1F) ≡ true
full = refl

zero : included C A (λ _ (_ : Fin 1) → 0F) ≡ false
zero = refl
