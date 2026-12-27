{-# OPTIONS --safe --without-K #-}
-- Gram matrices under linear changes of the vectors.
--
-- If b′ₓ = Σₐ E(x, a)·bₐ, stated through the form as
--   ⟨b′ₓ, w⟩ = Σₐ E(x, a)·⟨bₐ, w⟩ for every w,
-- then Gram(b′) = E·Gram(b)·Eᵀ (`transform`), so
--   det Gram(b′) = det E · det Gram(b) · det Eᵀ.
-- For E unitriangular, det Gram(b′) = det Gram(b) (`unitriangular`). In
-- LLL a size-reduction step bᵢ ← bᵢ − c·bⱼ (j < i) has such an E, so it
-- leaves every prefix Gram determinant, and the potential, unchanged.
-- Reference: A. K. Lenstra, H. W. Lenstra, L. Lovász, "Factoring
-- polynomials with rational coefficients", Math. Ann. 261 (1982),
-- 515–534, §1.
open import Algebra.Bundles using (CommutativeRing)
import Lattice.GramSchmidt as GS
module Lattice.GramCombination {r ℓ} (R : CommutativeRing r ℓ) {v} {V : Set v} (F : GS.Form R V) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; _<_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum; *-distribʳ-sum)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _ᵀ; _≋_)
open import Matrix.Determinant R using (det; det-mul; det-cong)
open import Matrix.Determinant.Triangular R using (lower; upper; prod-one)
open import Matrix.Determinant.Transpose R using (det-transpose)
open GS.Form F

gram : ∀ {k} → (Fin k → V) → Matrix k k
gram b i l = ⟨ b i , b l ⟩

module _ {k} (b b′ : Fin k → V) (E : Matrix k k)
  (combination : ∀ x w → ⟨ b′ x , w ⟩ ≈ sum (λ a → E x a * ⟨ b a , w ⟩)) where

  transform : gram b′ ≋ E · gram b · E ᵀ
  transform x y = begin
    ⟨ b′ x , b′ y ⟩
      ≈⟨ combination x (b′ y) ⟩
    sum (λ a → E x a * ⟨ b a , b′ y ⟩)
      ≈⟨ sum-cong-≋ {k} (λ a → *-congˡ (trans (symmetric _ _) (combination y (b a)))) ⟩
    sum (λ a → E x a * sum (λ c → E y c * ⟨ b c , b a ⟩))
      ≈⟨ sum-cong-≋ {k} (λ a → *-distribˡ-sum {k} (E x a) (λ c → E y c * ⟨ b c , b a ⟩)) ⟩
    sum (λ a → sum (λ c → E x a * (E y c * ⟨ b c , b a ⟩)))
      ≈⟨ Algebra.Properties.CommutativeMonoid.Sum.∑-comm +-commutativeMonoid {k} {k} (λ a c → E x a * (E y c * ⟨ b c , b a ⟩)) ⟩
    sum (λ c → sum (λ a → E x a * (E y c * ⟨ b c , b a ⟩)))
      ≈⟨ sum-cong-≋ {k} (λ c → trans (sum-cong-≋ {k} (λ a → arrange (E x a) (E y c) ⟨ b c , b a ⟩ ⟨ b a , b c ⟩ (symmetric _ _)))
           (sym (*-distribʳ-sum (E y c) (λ a → E x a * ⟨ b a , b c ⟩)))) ⟩
    sum (λ c → sum (λ a → E x a * ⟨ b a , b c ⟩) * E y c) ∎
    where
    import Algebra.Properties.CommutativeMonoid.Sum
    arrange : ∀ p q s t → s ≈ t → p * (q * s) ≈ p * t * q
    arrange p q s t e = trans (*-congˡ (trans (*-congˡ e) (*-comm q t))) (sym (*-assoc p t q))

  determinant : det (gram b′) ≈ det E * det (gram b) * det (E ᵀ)
  determinant = trans (det-cong transform) (trans (det-mul (E · gram b) (E ᵀ)) (*-congʳ (det-mul E (gram b))))

  unitriangular : (∀ i j → i < j → E i j ≈ 0#) → (∀ i → E i i ≈ 1#) → det (gram b′) ≈ det (gram b)
  unitriangular above one = begin
    det (gram b′)                        ≈⟨ determinant ⟩
    det E * det (gram b) * det (E ᵀ)     ≈⟨ *-cong (*-congʳ detE) (trans (det-transpose E) detE) ⟩
    1# * det (gram b) * 1#               ≈⟨ trans (*-identityʳ _) (*-identityˡ _) ⟩
    det (gram b) ∎
    where
    detE : det E ≈ 1#
    detE = trans (lower E above) (prod-one one)
