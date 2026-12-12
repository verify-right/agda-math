{-# OPTIONS --safe --without-K #-}
-- Gram determinants do not depend on the order of the vectors.
--
-- For a symmetric bilinear form and a permutation σ of Fin k (with inverse
-- τ), the Gram matrix of b ∘ σ is P·G·Pᵀ with G the Gram matrix of b and
-- P(i, j) = [σ i = j] (`reorder`). Since P·Pᵀ = I, det P·det Pᵀ = 1 and
--   det Gram(b ∘ σ) = det Gram(b)                                (`gram-permute`),
-- by `Matrix.Determinant.det-mul`. In LLL, exchanging b_k and b_{k+1}
-- therefore leaves the Gram determinants of all prefixes of length ≥ k + 2
-- unchanged; only the prefix ending at the exchanged position changes
-- (`Lattice.SwapPotential.potential-drop`).
-- Reference: standard linear algebra (S. Lang, Algebra, rev. 3rd ed.,
-- Chapter XIII, §4).
open import Algebra.Bundles using (CommutativeRing)
import Lattice.GramSchmidt as GS
module Lattice.GramPermute {r ℓ} (R : CommutativeRing r ℓ) {v} {V : Set v} (F : GS.Form R V) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (does)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _ᵀ; I; _≋_; delta-left; delta-right)
open import Matrix.Determinant R using (det; det-mul; det-cong; det-identity)
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Counting.Finite using (does-⇔)
open GS.Form F

gram : ∀ {k} → (Fin k → V) → Matrix k k
gram b i l = ⟨ b i , b l ⟩

private
  I-dec : ∀ {k} (x y : Fin k) → I x y E.≡ (if does (x ≟ y) then 1# else 0#)
  I-dec zero zero = E.refl
  I-dec zero (suc y) = E.refl
  I-dec (suc x) zero = E.refl
  I-dec (suc x) (suc y) = I-dec x y

  I-sym : ∀ {k} (x y : Fin k) → I x y E.≡ I y x
  I-sym x y = E.trans (I-dec x y) (E.trans (E.cong (λ b → if b then 1# else 0#) (does-⇔ E.sym E.sym (x ≟ y) (y ≟ x))) (E.sym (I-dec y x)))

module _ {k} (σ τ : Fin k → Fin k) (τσ : ∀ i → τ (σ i) E.≡ i) where

  private
    I-perm : ∀ x y → I (σ x) (σ y) E.≡ I x y
    I-perm x y = E.trans (I-dec (σ x) (σ y)) (E.trans
      (E.cong (λ b → if b then 1# else 0#) (does-⇔ (λ e → E.trans (E.sym (τσ x)) (E.trans (E.cong τ e) (τσ y))) (E.cong σ) (σ x ≟ σ y) (x ≟ y)))
      (E.sym (I-dec x y)))

    P : Matrix k k
    P i j = I (σ i) j

  reorder : ∀ (b : Fin k → V) → gram (λ i → b (σ i)) ≋ P · gram b · P ᵀ
  reorder b i l = sym (begin
    sum (λ c → sum (λ a → I (σ i) a * gram b a c) * I (σ l) c)
      ≈⟨ sum-cong-≋ {k} (λ c → *-cong (delta-left (σ i) (λ a → gram b a c)) (reflexive (I-sym (σ l) c))) ⟩
    sum (λ c → gram b (σ i) c * I c (σ l))
      ≈⟨ delta-right (σ l) (λ c → gram b (σ i) c) ⟩
    gram b (σ i) (σ l) ∎)

  gram-permute : ∀ (b : Fin k → V) → det (gram (λ i → b (σ i))) ≈ det (gram b)
  gram-permute b = begin
    det (gram (λ i → b (σ i)))
      ≈⟨ det-cong (reorder b) ⟩
    det (P · gram b · P ᵀ)
      ≈⟨ trans (det-mul (P · gram b) (P ᵀ)) (*-congʳ (det-mul P (gram b))) ⟩
    det P * det (gram b) * det (P ᵀ)
      ≈⟨ trans (*-assoc _ _ _) (trans (*-congˡ (*-comm _ _)) (sym (*-assoc _ _ _))) ⟩
    det P * det (P ᵀ) * det (gram b)
      ≈⟨ *-congʳ (trans (sym (det-mul P (P ᵀ))) (trans (det-cong unit) (det-identity k))) ⟩
    1# * det (gram b)
      ≈⟨ *-identityˡ _ ⟩
    det (gram b) ∎
    where
    unit : P · P ᵀ ≋ I
    unit i l = trans (delta-left (σ i) (λ a → I (σ l) a)) (reflexive (E.trans (I-perm l i) (I-sym l i)))
