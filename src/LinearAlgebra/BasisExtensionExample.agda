{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃, the vector (1, 1) extends to a basis of 𝔽₃² of size 2 that
-- contains it.
module LinearAlgebra.BasisExtensionExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Product.Base using (∃; _,_; proj₁)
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

open import LinearAlgebra.BasisExtension (CommutativeRing.isCommutativeRing 𝔽₃) Data.Fin.Properties._≟_ inverse (λ ())

v₀ : Fin 1 → Fin 2 → Fin 3
v₀ _ _ = 1F

v₀-independent : Independent v₀
v₀-independent c h 0F with c 0F | h 0F
... | 0F | _ = refl
... | 1F | ()
... | 2F | ()

size : rank (proj₁ (basis v₀ v₀-independent)) ≡ 2
size = refl
