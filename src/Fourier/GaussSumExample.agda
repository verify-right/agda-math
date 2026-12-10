{-# OPTIONS --safe --without-K #-}
-- F = 𝔽₃, values in ℤ/7, where 2 is a primitive cube root of unity.
-- χ is the Legendre symbol (χ(1) = 1, χ(2) = −1 = 6), χ′ = χ, and
-- ψ(x) = 2^x. Then G(χ, ψ) = 2 + 6·4 = 5, Σ_y χ(y)ψ(−y) = 4 + 6·2 = 2,
-- and their product is 10 = 3 in ℤ/7, as `gauss-norm` states.
module Fourier.GaussSumExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Fin.Properties using (_≟_; all?)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₃ ℤ/7 : CommutativeRing _ _
𝔽₃ = ring (modular 2) (from-yes (laws? (modular 2)))
ℤ/7 = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing ℤ/7 using (_*_; _+_)
open CommutativeRing 𝔽₃ using () renaming (_*_ to _⊗_; _+_ to _⊕_; -_ to ⊖_)

inverse : ∀ y → ¬ y ≡ 0F → ∃ λ z → y ⊗ z ≡ 1F
inverse 0F ne = ⊥-elim (ne refl)
inverse 1F _ = 1F , refl
inverse 2F _ = 2F , refl

open import Fourier.GaussSum ℤ/7 (CommutativeRing.isCommutativeRing 𝔽₃) inverse
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid ℤ/7) using (sum)

χ ψ : Fin 3 → Fin 7
χ 0F = 0F
χ 1F = 1F
χ 2F = 6F
ψ 0F = 1F
ψ 1F = 2F
ψ 2F = 4F

characters : Characters
characters = record
  { χ = χ ; χ′ = χ ; ψ = ψ
  ; χ-mul = from-yes (all? λ x → all? λ y → χ (x ⊗ y) ≟ χ x * χ y)
  ; χ-one = refl ; χ-zero = refl ; χ′-zero = refl
  ; χ-inverse = λ { 0F ne → ⊥-elim (ne refl) ; 1F _ → refl ; 2F _ → refl }
  ; χ-sum = refl
  ; ψ-add = from-yes (all? λ x → all? λ y → ψ (x ⊕ y) ≟ ψ x * ψ y)
  ; ψ-zero = refl
  ; ψ-primitive = λ { 0F ne → ⊥-elim (ne refl) ; 1F _ → refl ; 2F _ → refl } }

G G′ : Fin 7
G = gauss χ ψ
G′ = sum (λ y → χ y * ψ (⊖ y))

values : G ≡ 5F × G′ ≡ 2F × G * G′ ≡ 3F
values = refl , refl , refl

norm : G * G′ ≡ card
norm = gauss-norm characters

-- χ is quadratic, so G² = χ(−1)·3 = 6·3 = 4 = 5² in ℤ/7.
square : G * G ≡ χ (⊖ 1F) * card
square = gauss-square characters (λ _ → refl)
