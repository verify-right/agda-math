{-# OPTIONS --safe --without-K #-}
-- The Gram determinant is the product of the squared Gram–Schmidt lengths.
--
-- For an anisotropic symmetric bilinear form and vectors b₀, …, b_{k−1},
--   det (⟨bᵢ, bₗ⟩)ᵢₗ = ∏ⱼ ⟨b*ⱼ, b*ⱼ⟩                               (`gram-product`).
-- Proof: by `Lattice.GramExpansion.expand` and orthogonality of b*,
-- ⟨b*ⱼ, bₗ⟩ = L(l, j)·⟨b*ⱼ, b*ⱼ⟩, so the Gram matrix is L·M with
-- M(j, l) = L(l, j)·⟨b*ⱼ, b*ⱼ⟩. L is lower unitriangular (det 1) and M is
-- upper triangular with diagonal ⟨b*ⱼ, b*ⱼ⟩ (`Matrix.Determinant.Triangular`);
-- multiply with `Matrix.Determinant.det-mul`.
-- For an integral lattice basis the left side is an integer; this is the
-- potential used in the termination proof of LLL.
-- Reference: A. K. Lenstra, H. W. Lenstra, L. Lovász, "Factoring
-- polynomials with rational coefficients", Math. Ann. 261 (1982),
-- 515–534, §1.
open import Algebra.Bundles using (CommutativeRing)
import Lattice.GramSchmidt as GS
module Lattice.GramDeterminantProduct {r ℓ} (R : CommutativeRing r ℓ) (D : GS.Division R)
  {v} {V : Set v} (F : GS.Form R V) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; _<_)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (Dec; yes; no; ¬_; does)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_)
open import Matrix.Determinant R using (det; det-mul; det-cong)
open import Matrix.Determinant.Triangular R using (prod; prod-cong; prod-one; upper; lower)
open GS R using (sum-single)
open GS.Form F
open GS.Orthogonalize R D F
open import Lattice.GramExpansion R D F using (L; expand)

gram : ∀ {k} → (Fin k → V) → Matrix k k
gram b i l = ⟨ b i , b l ⟩

module _ (aniso : Anisotropic) {k} (b : Fin k → V) where

  private
    N : Fin k → Carrier
    N j = ⟨ gram-schmidt b j , gram-schmidt b j ⟩

    M : Matrix k k
    M j l = L b l j * N j

    pick-no : ∀ {p} {P : Set p} (d : Dec P) {x y : Carrier} → ¬ P → (if does d then x else y) E.≡ y
    pick-no (yes p) ¬p = ⊥-elim (¬p p)
    pick-no (no _) _ = E.refl

    pick-yes : ∀ {p} {P : Set p} (d : Dec P) {x y : Carrier} → P → (if does d then x else y) E.≡ x
    pick-yes (yes _) _ = E.refl
    pick-yes (no ¬p) p = ⊥-elim (¬p p)

    -- L(i, j) = 0 above the diagonal and 1 on it.
    L-above : ∀ i j → i < j → L b i j ≈ 0#
    L-above i j i<j = reflexive (E.trans (pick-no (j FP.<? i) (λ j<i → ℕP.<-asym i<j j<i))
                                         (pick-no (i FP.≟ j) (λ e → ℕP.<-irrefl (E.cong Data.Fin.Base.toℕ e) i<j)))
      where import Data.Fin.Base

    L-diagonal : ∀ i → L b i i ≈ 1#
    L-diagonal i = reflexive (E.trans (pick-no (i FP.<? i) (ℕP.<-irrefl E.refl)) (pick-yes (i FP.≟ i) E.refl))

    -- ⟨b*ⱼ, bₗ⟩ = L(l, j)·N(j).
    column : ∀ j l → ⟨ gram-schmidt b j , b l ⟩ ≈ M j l
    column j l = begin
      ⟨ gram-schmidt b j , b l ⟩
        ≈⟨ symmetric _ _ ⟩
      ⟨ b l , gram-schmidt b j ⟩
        ≈⟨ expand b l (gram-schmidt b j) ⟩
      sum (λ m → L b l m * ⟨ gram-schmidt b m , gram-schmidt b j ⟩)
        ≈⟨ sum-single (λ m → L b l m * ⟨ gram-schmidt b m , gram-schmidt b j ⟩) j
             (λ m ne → trans (*-congˡ (orthogonal aniso b m j ne)) (zeroʳ _)) ⟩
      M j l ∎

    factor : ∀ i l → gram b i l ≈ (L b · M) i l
    factor i l = trans (expand b i (b l)) (sum-cong-≋ {k} (λ j → *-congˡ (column j l)))

  gram-product : det (gram b) ≈ prod N
  gram-product = begin
    det (gram b)              ≈⟨ det-cong factor ⟩
    det (L b · M)             ≈⟨ det-mul (L b) M ⟩
    det (L b) * det M         ≈⟨ *-cong (trans (lower (L b) L-above) (prod-one L-diagonal))
                                       (trans (upper M (λ j l l<j → trans (*-congʳ (L-above l j l<j)) (zeroˡ _)))
                                              (prod-cong (λ j → trans (*-congʳ (L-diagonal j)) (*-identityˡ _)))) ⟩
    1# * prod N               ≈⟨ *-identityˡ _ ⟩
    prod N ∎
