{-# OPTIONS --safe --without-K #-}
-- Chi-square divergence of product laws, in density form.
--
-- With pᵢ = qᵢ·tᵢ (`Algebra.ChiSquare`), the product law p₁⊗p₂ has density
-- t₁⊗t₂ with respect to q₁⊗q₂. Over any commutative ring:
--   Σ_{a,b} (q₁q₂)(t₁t₂)² = (Σ q₁t₁²)(Σ q₂t₂²)        (`moment-product`),
-- i.e. 1 + D₂(p₁⊗p₂‖q₁⊗q₂) = (1 + D₂(p₁‖q₁))(1 + D₂(p₂‖q₂)); and the
-- product density is normalised when both factors are (`normalised`).
-- Both are instances of `Algebra.GramProduct.gram-product`
-- (⟨u, u′⟩⟨v, v′⟩ = ⟨u ⊗ v, u′ ⊗ v′⟩).
-- Reference: Tsybakov, Introduction to Nonparametric Estimation (2009),
-- Section 2.4 (tensorization of χ²).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.ChiSquareProduct {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Algebra.GramProduct R using (gram-product)
open import Ring.IntegerSolver R using (solve; _:*_; _:=_)

module _ {A B : ℕ} (q₁ t₁ : Fin A → Carrier) (q₂ t₂ : Fin B → Carrier) where

  moment-product : sum (λ a → sum (λ b → (q₁ a * q₂ b) * ((t₁ a * t₂ b) * (t₁ a * t₂ b))))
                 ≈ sum (λ a → q₁ a * (t₁ a * t₁ a)) * sum (λ b → q₂ b * (t₂ b * t₂ b))
  moment-product = sym (trans (gram-product q₁ (λ a → t₁ a * t₁ a) q₂ (λ b → t₂ b * t₂ b))
    (sum-cong-≋ {A} (λ a → sum-cong-≋ {B} (λ b →
      solve 4 (λ x y z w → (x :* z) :* ((y :* y) :* (w :* w)) := (x :* z) :* ((y :* w) :* (y :* w))) refl (q₁ a) (t₁ a) (q₂ b) (t₂ b)))))

  normalised : sum (λ a → q₁ a * t₁ a) ≈ 1# → sum (λ b → q₂ b * t₂ b) ≈ 1# →
    sum (λ a → sum (λ b → (q₁ a * q₂ b) * (t₁ a * t₂ b))) ≈ 1#
  normalised h₁ h₂ = trans (sym (gram-product q₁ t₁ q₂ t₂)) (trans (*-cong h₁ h₂) (*-identityˡ 1#))
