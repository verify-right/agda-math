{-# OPTIONS --safe --without-K #-}
-- Deciding bounded Macaulay certificates over a finite field.
--
-- For a Macaulay matrix M (`Certificate.Macaulay.Box.Macaulay`) and the
-- column j₁ of the constant monomial, exactly one of the following holds
-- (`decide-certificate`):
--   * coefficients g with g·M = e_{j₁}: a certificate that the system has
--     no common zero (`Macaulay.refutes`);
--   * a functional y on the box with M·y = 0 and y_{j₁} ≠ 0: no
--     certificate with these rows exists.
-- More generally `decide-consequence` decides g·M = b for any target b,
-- the coefficient vector of a consequence G = Σ aᵢFᵢ (`Macaulay.consequence`);
-- the two outcomes exclude each other (`exclusive`).
-- The second outcome says nothing about common zeros: a larger box or
-- more shifts may still produce a certificate. This is
-- `LinearAlgebra.Inconsistency.certify` applied to Mᵀ.
-- Related: OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/Shared/EffectiveNull/Certificate.lean,
--   `exists_zero_iff` (the source's completeness claim is not formalized).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Certificate.MacaulayDecide {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (trans; sym)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; dot; Kernel; Field)
open import LinearAlgebra.Inconsistency isField _≟_ inverse using (certify; transpose; refutes)
open import Data.Empty using (⊥)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_*_; 0#; 1#; *-comm)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋)

-- The unit row e_{j₁}.
e : ∀ {N} → Fin N → Row N
e j₁ j = if does (j₁ ≟ j) then 1# else 0#

-- Bounded consequence certificates: for a target row b (the coefficient
-- vector of G on the box), either g·M = b or a functional y with M·y = 0
-- and b·y ≠ 0 shows that no g with g·M = b exists (`exclusive`).
decide-consequence : ∀ {r N} (M : Matrix r N) (b : Row N) →
  (Σ (Row r) λ g → ∀ j → sum (λ ρ → g ρ * M ρ j) ≡ b j) ⊎
  (Σ (Row N) λ y → (∀ ρ → dot (M ρ) y ≡ 0#) × dot b y ≢ 0#)
decide-consequence M b with certify (transpose M) b
... | inj₁ (g , sol) = inj₁ (g , λ j → trans (sum-cong-≋ (λ ρ → *-comm (g ρ) (M ρ j))) (sol j))
... | inj₂ (y , kernel , sep) = inj₂ (y , kernel , sep)

exclusive : ∀ {r N} (M : Matrix r N) (b : Row N) g y →
  (∀ j → sum (λ ρ → g ρ * M ρ j) ≡ b j) → (∀ ρ → dot (M ρ) y ≡ 0#) → dot b y ≢ 0# → ⊥
exclusive M b g y sol kernel sep = refutes (transpose M) b y (kernel , sep) g
  (λ j → trans (sum-cong-≋ (λ ρ → *-comm (M ρ j) (g ρ))) (sol j))

decide-certificate : ∀ {r N} (M : Matrix r N) (j₁ : Fin N) →
  (Σ (Row r) λ g → ∀ j → sum (λ ρ → g ρ * M ρ j) ≡ e j₁ j) ⊎
  (Σ (Row N) λ y → (∀ ρ → dot (M ρ) y ≡ 0#) × dot (e j₁) y ≢ 0#)
decide-certificate M j₁ = decide-consequence M (e j₁)
