{-# OPTIONS --safe --without-K #-}
-- Quantitative intertwining: for contractions a, b,
--   ‖p(a)·w - w·q(b)‖ ≤ (Σₖ k‖qₖ‖) ‖a·w - w·b‖
-- when the coefficients satisfy pₖ·w = w·qₖ, as scalars do.
-- Norms take values in a commutative semiring V with a preorder for which
-- + and * are monotone on all of V (for example ℕ, or the non-negative
-- rationals or reals).
open import Algebra.Bundles using (Ring; CommutativeSemiring)
open import Algebra.Module.Bundles using (Bimodule)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsPreorder)
module Intertwining.Bound {r ℓr s ℓs m ℓm v ℓv ℓ≤}
  {R : Ring r ℓr} {S : Ring s ℓs} (M : Bimodule R S m ℓm)
  (V : CommutativeSemiring v ℓv)
  (_≤_ : Rel (CommutativeSemiring.Carrier V) ℓ≤)
  (≤-isPreorder : IsPreorder (CommutativeSemiring._≈_ V) _≤_)
  (+-mono : ∀ {a b c d} → a ≤ b → c ≤ d →
    CommutativeSemiring._+_ V a c ≤ CommutativeSemiring._+_ V b d)
  (*-mono : ∀ {a b c d} → a ≤ b → c ≤ d →
    CommutativeSemiring._*_ V a c ≤ CommutativeSemiring._*_ V b d)
  where

open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Fin.Base as F using ()
open import Relation.Binary.Bundles using (Preorder)
import Polynomial.Vector
open import Polynomial.Perturbation M using (δ; eval-defect; defect-zero)
open import Polynomial.Intertwining (Bimodule.bisemimodule M) using (Intertwines; Coefficients)
private
  module R = Ring R
  module S = Ring S
  module V = CommutativeSemiring V
  module M = Bimodule M
  module A = Polynomial.Vector R.semiring
  module B = Polynomial.Vector S.semiring

  preorder : Preorder v ℓv ℓ≤
  preorder = record { isPreorder = ≤-isPreorder }
  module P = IsPreorder ≤-isPreorder
open import Relation.Binary.Reasoning.Preorder preorder

infix 4 _≼_
_≼_ : Rel V.Carrier ℓ≤
_≼_ = _≤_

-- Norm laws on S and on M. On R only the contraction hypothesis is used.
record Norms : Set (r ⊔ s ⊔ m ⊔ ℓs ⊔ ℓm ⊔ v ⊔ ℓv ⊔ ℓ≤) where
  field
    ‖_‖ᴿ : R.Carrier → V.Carrier
    ‖_‖ˢ : S.Carrier → V.Carrier
    ‖_‖ᴹ : M.Carrierᴹ → V.Carrier
    ᴹ-cong : ∀ {x y} → x M.≈ᴹ y → ‖ x ‖ᴹ V.≈ ‖ y ‖ᴹ
    ˢ-zero : ‖ S.0# ‖ˢ ≼ V.0#
    ᴹ-zero : ‖ M.0ᴹ ‖ᴹ ≼ V.0#
    ˢ-+ : ∀ x y → ‖ x S.+ y ‖ˢ ≼ ‖ x ‖ˢ V.+ ‖ y ‖ˢ
    ᴹ-+ : ∀ x y → ‖ x M.+ᴹ y ‖ᴹ ≼ ‖ x ‖ᴹ V.+ ‖ y ‖ᴹ
    ˢ-* : ∀ x y → ‖ x S.* y ‖ˢ ≼ ‖ x ‖ˢ V.* ‖ y ‖ˢ
    ᴹ-*ₗ : ∀ a x → ‖ a M.*ₗ x ‖ᴹ ≼ ‖ a ‖ᴿ V.* ‖ x ‖ᴹ
    ᴹ-*ᵣ : ∀ x b → ‖ x M.*ᵣ b ‖ᴹ ≼ ‖ x ‖ᴹ V.* ‖ b ‖ˢ

module _ (N : Norms) where
  open Norms N

  -- Σₖ ‖qₖ‖ and Σₖ k‖qₖ‖, in Horner form.
  l1 : ∀ {n} → Vec S.Carrier n → V.Carrier
  l1 [] = V.0#
  l1 (y ∷ ys) = ‖ y ‖ˢ V.+ l1 ys

  weight : ∀ {n} → Vec S.Carrier n → V.Carrier
  weight [] = V.0#
  weight (y ∷ ys) = weight ys V.+ l1 ys

  -- ‖q(b)‖ ≼ Σₖ ‖qₖ‖ for a contraction b.
  eval-bound : ∀ {n} (ys : Vec S.Carrier n) b → ‖ b ‖ˢ ≼ V.1# → ‖ B.eval ys b ‖ˢ ≼ l1 ys
  eval-bound [] b hb = ˢ-zero
  eval-bound (y ∷ ys) b hb = begin
    ‖ y S.+ b S.* B.eval ys b ‖ˢ          ≲⟨ ˢ-+ y _ ⟩
    ‖ y ‖ˢ V.+ ‖ b S.* B.eval ys b ‖ˢ      ≲⟨ +-mono P.refl (ˢ-* b _) ⟩
    ‖ y ‖ˢ V.+ ‖ b ‖ˢ V.* ‖ B.eval ys b ‖ˢ  ≲⟨ +-mono P.refl (*-mono hb (eval-bound ys b hb)) ⟩
    ‖ y ‖ˢ V.+ V.1# V.* l1 ys              ≈⟨ V.+-cong V.refl (V.*-identityˡ (l1 ys)) ⟩
    l1 (y ∷ ys)                            ∎

  private
    exact : ∀ {x w y} → Intertwines x w y → δ w x y M.≈ᴹ M.0ᴹ
    exact {w = w} {y} h = M.≈ᴹ-trans (M.+ᴹ-congʳ h) (M.-ᴹ‿inverseʳ (w M.*ᵣ y))

    rearrange : ∀ W L D → V.0# V.+ (V.1# V.* (W V.* D) V.+ D V.* L) V.≈ (W V.+ L) V.* D
    rearrange W L D = V.trans (V.+-identityˡ _)
      (V.trans (V.+-cong (V.*-identityˡ _) (V.*-comm D L)) (V.sym (V.distribʳ D W L)))

  -- ‖p(a)·w - w·q(b)‖ ≼ (Σₖ k‖qₖ‖) ‖a·w - w·b‖.
  defect-bound : ∀ {n} (xs : Vec R.Carrier n) (ys : Vec S.Carrier n) w a b →
    ‖ a ‖ᴿ ≼ V.1# → ‖ b ‖ˢ ≼ V.1# → Coefficients xs w ys →
    ‖ δ w (A.eval xs a) (B.eval ys b) ‖ᴹ ≼ weight ys V.* ‖ δ w a b ‖ᴹ
  defect-bound [] [] w a b ha hb cs = begin
    ‖ δ w R.0# S.0# ‖ᴹ    ≈⟨ ᴹ-cong (defect-zero w) ⟩
    ‖ M.0ᴹ ‖ᴹ             ≲⟨ ᴹ-zero ⟩
    V.0#                   ≈⟨ V.zeroˡ _ ⟨
    V.0# V.* ‖ δ w a b ‖ᴹ  ∎
  defect-bound (x ∷ xs) (y ∷ ys) w a b ha hb cs = begin
    ‖ δ w (A.eval (x ∷ xs) a) (B.eval (y ∷ ys) b) ‖ᴹ
      ≈⟨ ᴹ-cong (eval-defect w x y xs ys a b) ⟩
    ‖ δ w x y M.+ᴹ (a M.*ₗ D M.+ᴹ Δ M.*ᵣ F) ‖ᴹ
      ≲⟨ ᴹ-+ _ _ ⟩
    ‖ δ w x y ‖ᴹ V.+ ‖ a M.*ₗ D M.+ᴹ Δ M.*ᵣ F ‖ᴹ
      ≲⟨ +-mono (P.trans (P.reflexive (ᴹ-cong (exact (cs F.zero)))) ᴹ-zero) (ᴹ-+ _ _) ⟩
    V.0# V.+ (‖ a M.*ₗ D ‖ᴹ V.+ ‖ Δ M.*ᵣ F ‖ᴹ)
      ≲⟨ +-mono P.refl (+-mono (ᴹ-*ₗ a D) (ᴹ-*ᵣ Δ F)) ⟩
    V.0# V.+ (‖ a ‖ᴿ V.* ‖ D ‖ᴹ V.+ ‖ Δ ‖ᴹ V.* ‖ F ‖ˢ)
      ≲⟨ +-mono P.refl (+-mono (*-mono ha (defect-bound xs ys w a b ha hb (λ i → cs (F.suc i))))
           (*-mono P.refl (eval-bound ys b hb))) ⟩
    V.0# V.+ (V.1# V.* (weight ys V.* ‖ Δ ‖ᴹ) V.+ ‖ Δ ‖ᴹ V.* l1 ys)
      ≈⟨ rearrange (weight ys) (l1 ys) ‖ Δ ‖ᴹ ⟩
    weight (y ∷ ys) V.* ‖ Δ ‖ᴹ
      ∎
    where
    D = δ w (A.eval xs a) (B.eval ys b)
    Δ = δ w a b
    F = B.eval ys b
