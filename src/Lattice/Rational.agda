{-# OPTIONS --safe --without-K #-}
-- Exact Gram–Schmidt over ℚ for the standard dot product. Every family
-- produced is pairwise orthogonal (`orthogonal-ℚ`). Integer bases embed
-- into ℚⁿ, and the squared lengths of the Gram–Schmidt vectors, the Gram
-- matrix and the product of squared lengths are computed exactly.
module Lattice.Rational where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _/_; ≢-nonZero; nonNegative; 1/_)
import Data.Rational.Properties as QP
open QP using (+-*-commutativeRing; ≤-total; ≤-refl; ≤-antisym; neg-antimono-≤; +-mono-≤; *-inverseʳ)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Ring (CommutativeRing.ring +-*-commutativeRing) using ([-x][-y]≈xy)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring +-*-commutativeRing) using (sum; sum-cong-≋)
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (Matrix)
open import Lattice.GramSchmidt +-*-commutativeRing public

division : Division
division = record
  { zero? = λ x → x QP.≟ 0ℚ
  ; inverse = λ x nz → 1/_ x {{≢-nonZero nz}}
  ; inverse-right = λ x nz → *-inverseʳ x {{≢-nonZero nz}}
  }

------------------------------------------------------------------------
-- The dot product on ℚⁿ is positive definite, hence anisotropic.

private
  square-nonneg : ∀ p → 0ℚ ≤ p ℚ.* p
  square-nonneg p with ≤-total 0ℚ p
  ... | inj₁ 0≤p = QP.nonNegative⁻¹ (p ℚ.* p) {{QP.nonNeg*nonNeg⇒nonNeg p {{nonNegative 0≤p}} p {{nonNegative 0≤p}}}}
  ... | inj₂ p≤0 = subst (0ℚ ≤_) ([-x][-y]≈xy p p)
    (QP.nonNegative⁻¹ (ℚ.- p ℚ.* ℚ.- p) {{QP.nonNeg*nonNeg⇒nonNeg (ℚ.- p) {{n}} (ℚ.- p) {{n}}}})
    where n = nonNegative (neg-antimono-≤ p≤0)

  square-zero : ∀ p → p ℚ.* p ≡ 0ℚ → p ≡ 0ℚ
  square-zero p e with p QP.≟ 0ℚ
  ... | yes z = z
  ... | no nz = let instance _ = ≢-nonZero nz in begin
    p                       ≡⟨ sym (QP.*-identityʳ p) ⟩
    p ℚ.* 1ℚ                ≡⟨ cong (p ℚ.*_) (sym (*-inverseʳ p)) ⟩
    p ℚ.* (p ℚ.* 1/ p)      ≡⟨ sym (QP.*-assoc p p (1/ p)) ⟩
    (p ℚ.* p) ℚ.* 1/ p      ≡⟨ cong (ℚ._* 1/ p) e ⟩
    0ℚ ℚ.* 1/ p             ≡⟨ QP.*-zeroˡ (1/ p) ⟩
    0ℚ                      ∎
    where open E.≡-Reasoning

  sum-nonneg : ∀ {k} (f : Fin k → ℚ) → (∀ i → 0ℚ ≤ f i) → 0ℚ ≤ sum f
  sum-nonneg {zero} f n = ≤-refl
  sum-nonneg {suc k} f n = subst (_≤ f zero ℚ.+ sum (λ i → f (suc i))) (QP.+-identityʳ 0ℚ) (+-mono-≤ (n zero) (sum-nonneg (λ i → f (suc i)) (λ i → n (suc i))))

  -- Nonnegative terms with sum zero are zero.
  sum-zero-terms : ∀ {k} (f : Fin k → ℚ) → (∀ i → 0ℚ ≤ f i) → sum f ≡ 0ℚ → ∀ i → f i ≡ 0ℚ
  sum-zero-terms {suc k} f n e i = go i
    where
    rest = sum (λ i → f (suc i))
    rest≥0 = sum-nonneg (λ i → f (suc i)) (λ i → n (suc i))
    head : f zero ≡ 0ℚ
    head = ≤-antisym (subst (f zero ≤_) e (subst (_≤ f zero ℚ.+ rest) (QP.+-identityʳ (f zero)) (+-mono-≤ (≤-refl {f zero}) rest≥0))) (n zero)
    tail : rest ≡ 0ℚ
    tail = trans (sym (QP.+-identityˡ rest)) (trans (cong (ℚ._+ rest) (sym head)) e)
    go : ∀ i → f i ≡ 0ℚ
    go zero = head
    go (suc i) = sum-zero-terms (λ i → f (suc i)) (λ i → n (suc i)) tail i

anisotropic : ∀ n → Form.Anisotropic (dot n)
anisotropic n c e u = trans (sum-cong-≋ {n} (λ i → trans (cong (u i ℚ.*_) (zero-entry i)) (QP.*-zeroʳ (u i)))) (sum-zero n)
  where
  zero-entry : ∀ i → c i ≡ 0ℚ
  zero-entry i = square-zero (c i) (sum-zero-terms (λ i → c i ℚ.* c i) (λ i → square-nonneg (c i)) e i)

-- ⟨v, v⟩ ≥ 0.
self-nonneg : ∀ {n} (v : Fin n → ℚ) → 0ℚ ≤ sum (λ i → v i ℚ.* v i)
self-nonneg v = sum-nonneg (λ i → v i ℚ.* v i) (λ i → square-nonneg (v i))

-- p² ≥ 0.
square-nonnegative : ∀ p → 0ℚ ≤ p ℚ.* p
square-nonnegative = square-nonneg

------------------------------------------------------------------------
-- Gram–Schmidt on ℚⁿ.

module _ {n : ℕ} where
  open Orthogonalize division (dot n) public using (gram-schmidt; μ; coefficient)
  open Form (dot n) public using (⟨_,_⟩)

  orthogonal-ℚ : ∀ {k} (b : Fin k → Fin n → ℚ) → Form.Orthogonal (dot n) (gram-schmidt b)
  orthogonal-ℚ = Orthogonalize.orthogonal division (dot n) (anisotropic n)

  -- The Gram matrix of a family.
  gram : ∀ {k} → (Fin k → Fin n → ℚ) → Matrix k k
  gram b i j = ⟨ b i , b j ⟩

  -- ∏ᵢ ‖b*ᵢ‖², the squared covolume of the lattice spanned by b when b is
  -- linearly independent.
  covolume² : ∀ {k} → (Fin k → Fin n → ℚ) → ℚ
  covolume² {k} b = product (λ i → ⟨ gram-schmidt b i , gram-schmidt b i ⟩)
    where
    product : ∀ {k} → (Fin k → ℚ) → ℚ
    product {zero} f = 1ℚ
    product {suc k} f = f zero ℚ.* product (λ i → f (suc i))

-- The embedding ℤ → ℚ.
fromℤ : ℤ → ℚ
fromℤ z = z / 1

embed : ∀ {k n} → (Fin k → Fin n → ℤ) → Fin k → Fin n → ℚ
embed B i j = fromℤ (B i j)
