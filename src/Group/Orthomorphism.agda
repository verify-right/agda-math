{-# OPTIONS --safe --without-K #-}
-- Orthomorphisms and complete mappings of a group.
--
-- A map θ : G → G is a complete mapping if θ and x ↦ x·θ(x) are
-- bijections, and an orthomorphism if θ and x ↦ x⁻¹·θ(x) are bijections.
-- Bijections carry explicit two-sided inverses (`Bijection`), which is the
-- constructive form of `Function.Bijective`. Results:
--   * θ is a complete mapping iff x ↦ x·θ(x) is an orthomorphism
--     (`complete⇒orthomorphism`, `orthomorphism⇒complete`);
--   * the inverse of an orthomorphism is an orthomorphism (`orthomorphism-inverse`),
--     since x⁻¹·θ⁻¹(x) = (y⁻¹·θ(y))⁻¹ for y = θ⁻¹(x);
--   * both statements preserve normalization θ(1) = 1 (`normalized-…`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/GroupTheory/Finite/CompleteMapping/Basic.lean,
--   `PaperLib.Group.isCompleteMapping_iff_isOrthomorphism_mul`, and
--   PaperLib/GroupTheory/Finite/CompleteMapping/Orthomorphism.lean,
--   `PaperLib.Group.IsOrthomorphism.symm`,
--   `isNormalizedOrthomorphism_iff_isCompleteMapping_mul`.
-- Reference: A. B. Evans, Orthogonal Latin Squares Based on Groups,
-- Springer (2018), doi:10.1007/978-3-319-94430-2, §1.4. Orthomorphisms
-- define the Lai–Massey round structure (S. Vaudenay, "On the Lai–Massey
-- scheme", ASIACRYPT '99, doi:10.1007/978-3-540-48000-6_2).
open import Algebra.Bundles using (Group)
module Group.Orthomorphism {c ℓ} (G : Group c ℓ) where

open Group G renaming (_∙_ to _·_; ε to 1#)
open import Algebra.Properties.Group G using (⁻¹-involutive; ⁻¹-anti-homo-∙)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using (_⊔_)
open import Relation.Binary.Reasoning.Setoid setoid

Congruent : (Carrier → Carrier) → Set (c ⊔ ℓ)
Congruent f = ∀ {x y} → x ≈ y → f x ≈ f y

record Bijection (f : Carrier → Carrier) : Set (c ⊔ ℓ) where
  field
    cong : Congruent f
    inv : Carrier → Carrier
    inv-cong : Congruent inv
    right : ∀ x → f (inv x) ≈ x
    left : ∀ x → inv (f x) ≈ x
open Bijection

-- Bijections are closed under pointwise equality, composition and inverses.
transport : ∀ {f g} → (∀ x → f x ≈ g x) → Congruent g → Bijection f → Bijection g
transport {f} {g} e g-cong b = record
  { cong = g-cong ; inv = inv b ; inv-cong = inv-cong b
  ; right = λ x → trans (sym (e (inv b x))) (right b x)
  ; left = λ x → trans (inv-cong b (sym (e x))) (left b x) }

compose : ∀ {f g} → Bijection f → Bijection g → Bijection (λ x → f (g x))
compose {f} {g} bf bg = record
  { cong = λ e → cong bf (cong bg e) ; inv = λ x → inv bg (inv bf x)
  ; inv-cong = λ e → inv-cong bg (inv-cong bf e)
  ; right = λ x → trans (cong bf (right bg _)) (right bf x)
  ; left = λ x → trans (inv-cong bg (left bf _)) (left bg x) }

flip : ∀ {f} (b : Bijection f) → Bijection (inv b)
flip {f} b = record { cong = inv-cong b ; inv = f ; inv-cong = cong b ; right = left b ; left = right b }

inverse-bijection : Bijection _⁻¹
inverse-bijection = record
  { cong = ⁻¹-cong ; inv = _⁻¹ ; inv-cong = ⁻¹-cong
  ; right = ⁻¹-involutive ; left = ⁻¹-involutive }

CompleteMapping Orthomorphism : (Carrier → Carrier) → Set (c ⊔ ℓ)
CompleteMapping θ = Bijection θ × Bijection (λ x → x · θ x)
Orthomorphism θ = Bijection θ × Bijection (λ x → x ⁻¹ · θ x)

private
  cancel : ∀ x y → x ⁻¹ · (x · y) ≈ y
  cancel x y = begin
    x ⁻¹ · (x · y)  ≈⟨ assoc _ _ _ ⟨
    (x ⁻¹ · x) · y  ≈⟨ ∙-congʳ (inverseˡ x) ⟩
    1# · y          ≈⟨ identityˡ y ⟩
    y               ∎

complete⇒orthomorphism : ∀ {θ} → CompleteMapping θ → Orthomorphism (λ x → x · θ x)
complete⇒orthomorphism {θ} (bθ , bφ) =
  bφ , transport (λ x → sym (cancel x (θ x))) (λ e → ∙-cong (⁻¹-cong e) (∙-cong e (cong bθ e))) bθ

orthomorphism⇒complete : ∀ {θ} → Congruent θ → Orthomorphism (λ x → x · θ x) → CompleteMapping θ
orthomorphism⇒complete {θ} θ-cong (bφ , bψ) = transport (λ x → cancel x (θ x)) θ-cong bψ , bφ

-- For y = θ⁻¹(x): x⁻¹·θ⁻¹(x) ≈ (y⁻¹·θ(y))⁻¹.
orthomorphism-inverse : ∀ {θ} (o : Orthomorphism θ) → Orthomorphism (inv (proj₁ o))
orthomorphism-inverse {θ} (bθ , bψ) = flip bθ , transport step target-cong
  (compose inverse-bijection (compose bψ (flip bθ)))
  where
  g = inv bθ
  target-cong : Congruent (λ x → x ⁻¹ · g x)
  target-cong e = ∙-cong (⁻¹-cong e) (inv-cong bθ e)
  step : ∀ x → (g x ⁻¹ · θ (g x)) ⁻¹ ≈ x ⁻¹ · g x
  step x = begin
    (g x ⁻¹ · θ (g x)) ⁻¹       ≈⟨ ⁻¹-cong (∙-congˡ (right bθ x)) ⟩
    (g x ⁻¹ · x) ⁻¹             ≈⟨ ⁻¹-anti-homo-∙ _ _ ⟩
    x ⁻¹ · (g x ⁻¹) ⁻¹          ≈⟨ ∙-congˡ (⁻¹-involutive _) ⟩
    x ⁻¹ · g x                  ∎

------------------------------------------------------------------------
-- Normalized maps fix the identity

normalized-complete⇒orthomorphism : ∀ {θ : Carrier → Carrier} → θ 1# ≈ 1# → 1# · θ 1# ≈ 1#
normalized-complete⇒orthomorphism {θ} e = trans (identityˡ (θ 1#)) e

normalized-inverse : ∀ {θ} (o : Orthomorphism θ) → θ 1# ≈ 1# → inv (proj₁ o) 1# ≈ 1#
normalized-inverse (bθ , _) e = trans (inv-cong bθ (sym e)) (left bθ 1#)
