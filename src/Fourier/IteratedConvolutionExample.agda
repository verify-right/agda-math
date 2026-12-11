{-# OPTIONS --safe --without-K #-}
-- ℤ/2 over ℚ: blocks P₁ = {0, 1}, P₂ = {1} with uniform weights.
-- Pr[x₁ + x₂ = z] is 1/2 for both z; the Fourier formula reproduces it:
--   K f₁ = (1, 0), K f₂ = (1, −1), product (1, 0), (1/2)·L(1, 0) = 1/2.
module Fourier.IteratedConvolutionExample where

open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_)
import Data.Rational.Properties as ℚP
open import Data.Vec.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Algebra.Structures using (IsAbelianGroup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; isEquivalence; cong₂)
open import Fourier.Enumeration using (Group)
import Fourier.Two ℚP.+-*-commutativeRing as Two
open Two using (K; _⊕_; character; orthogonality)

xor-laws : IsAbelianGroup _≡_ _⊕_ 0F (λ x → x)
xor-laws = record
  { isGroup = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _⊕_ }
        ; assoc = assoc }
      ; identity = (λ _ → refl) , idʳ }
    ; inverse = inv , inv
    ; ⁻¹-cong = λ e → e }
  ; comm = comm }
  where
  assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
  assoc 0F y z = refl
  assoc 1F 0F z = refl
  assoc 1F 1F 0F = refl
  assoc 1F 1F 1F = refl
  idʳ : ∀ x → x ⊕ 0F ≡ x
  idʳ 0F = refl
  idʳ 1F = refl
  inv : ∀ x → x ⊕ x ≡ 0F
  inv 0F = refl
  inv 1F = refl
  comm : ∀ x y → x ⊕ y ≡ y ⊕ x
  comm 0F 0F = refl
  comm 0F 1F = refl
  comm 1F 0F = refl
  comm 1F 1F = refl

Z₂ : Group 2
Z₂ = record { _∙_ = _⊕_ ; e = 0F ; neg = λ x → x ; laws = xor-laws }

open import Fourier.IteratedConvolution ℚP.+-*-commutativeRing Z₂

half : ℚ
half = + 1 / 2

f₁ f₂ : Fin 2 → ℚ
f₁ _ = half
f₂ 0F = 0ℚ
f₂ 1F = 1ℚ

mass₀ : iterated (f₁ ∷ f₂ ∷ []) 0F ≡ half
mass₀ = refl

mass₁ : iterated (f₁ ∷ f₂ ∷ []) 1F ≡ half
mass₁ = refl

-- The Fourier expansion at z = 0, as an instance of the theorem.
fourier₀ = iterated-fourier K character (λ { 0F → refl ; 1F → refl }) {inv = half} orthogonality
  refl (f₁ ∷ f₂ ∷ []) 0F
