{-# OPTIONS --safe --without-K #-}
-- Convolution on a finite group.
--
-- For a group on Fin g (multiplication _∙_, inverse inv, unit e, laws as
-- equations) and functions f, h into a commutative semiring,
--   (f ∗ h)(x) = Σ_y f(y)·h(y⁻¹x).
-- Convolution is associative (`assoc`), with unit δ_e (`identityˡ`,
-- `identityʳ`): the group algebra. The proof substitutes z = y·w
-- (a bijection of G for fixed y) and uses (yw)⁻¹x = w⁻¹(y⁻¹x).
-- Related: `Fourier.SubgroupAverage.idempotent` (subgroup sums),
--   `Algebra.StabilizerSum.inner-sum-sum`.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Groups/CharacterTheory.lean (finite group algebra;
--   related result, convolution stated with explicit group laws).
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
module Algebra.GroupAlgebra {c ℓ} (R : CommutativeSemiring c ℓ)
  {g : ℕ} (_∙_ : Fin g → Fin g → Fin g) (inv : Fin g → Fin g) (e : Fin g)
  (assoc : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z))
  (unitˡ : ∀ x → e ∙ x ≡ x) (unitʳ : ∀ x → x ∙ e ≡ x)
  (invˡ : ∀ x → inv x ∙ x ≡ e) (invʳ : ∀ x → x ∙ inv x ≡ e) where

open CommutativeSemiring R
open import Data.Bool.Base using (if_then_else_)
open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Permutation using (permutation)
open import Relation.Nullary using (does)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum; *-distribʳ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
open import Combinatorics.IndependentDraws R using (delta)

_✶_ : (Fin g → Carrier) → (Fin g → Carrier) → Fin g → Carrier
(f ✶ h) x = sum (λ y → f y * h (inv y ∙ x))

δ : Fin g → Carrier
δ x = if does (x ≟ e) then 1# else 0#

private
  Σ-cong : ∀ {f h : Fin g → Carrier} → (∀ i → f i ≈ h i) → sum f ≈ sum h
  Σ-cong {f} {h} eq = CM.sum-cong-≋ {g} {f} {h} eq

  cancelˡ : ∀ a s → inv a ∙ (a ∙ s) ≡ s
  cancelˡ a s = P.trans (P.sym (assoc (inv a) a s)) (P.trans (P.cong (_∙ s) (invˡ a)) (unitˡ s))

  cancelʳ : ∀ a s → a ∙ (inv a ∙ s) ≡ s
  cancelʳ a s = P.trans (P.sym (assoc a (inv a) s)) (P.trans (P.cong (_∙ s) (invʳ a)) (unitˡ s))

  -- Σ_z f(z) = Σ_w f(y·w).
  shift : ∀ y (f : Fin g → Carrier) → sum f ≈ sum (λ w → f (y ∙ w))
  shift y f = CM.sum-permute f (permutation (y ∙_) (inv y ∙_) (cancelʳ y) (cancelˡ y))

  -- (yw)⁻¹x = w⁻¹(y⁻¹x), as (yw)·(w⁻¹(y⁻¹x)) = x.
  inv-∙ : ∀ y w x → inv (y ∙ w) ∙ x ≡ inv w ∙ (inv y ∙ x)
  inv-∙ y w x = P.trans (P.sym (cancelˡ (y ∙ w) (inv (y ∙ w) ∙ x))) (P.trans (P.cong (λ t → inv (y ∙ w) ∙ t) (P.trans (cancelʳ (y ∙ w) x) (P.sym (both))))
    (cancelˡ (y ∙ w) (inv w ∙ (inv y ∙ x))))
    where both : (y ∙ w) ∙ (inv w ∙ (inv y ∙ x)) ≡ x
          both = P.trans (assoc y w _) (P.trans (P.cong (y ∙_) (cancelʳ w (inv y ∙ x))) (cancelʳ y x))

assoc✶ : ∀ f h k x → ((f ✶ h) ✶ k) x ≈ (f ✶ (h ✶ k)) x
assoc✶ f h k x = begin
  sum (λ z → sum (λ y → f y * h (inv y ∙ z)) * k (inv z ∙ x))
    ≈⟨ Σ-cong (λ z → *-distribʳ-sum (k (inv z ∙ x)) (λ y → f y * h (inv y ∙ z))) ⟩
  sum (λ z → sum (λ y → f y * h (inv y ∙ z) * k (inv z ∙ x)))
    ≈⟨ CM.∑-comm {g} {g} (λ z y → f y * h (inv y ∙ z) * k (inv z ∙ x)) ⟩
  sum (λ y → sum (λ z → f y * h (inv y ∙ z) * k (inv z ∙ x)))
    ≈⟨ Σ-cong (λ y → shift y (λ z → f y * h (inv y ∙ z) * k (inv z ∙ x))) ⟩
  sum (λ y → sum (λ w → f y * h (inv y ∙ (y ∙ w)) * k (inv (y ∙ w) ∙ x)))
    ≈⟨ Σ-cong (λ y → Σ-cong (λ w → trans (*-cong (*-congˡ (reflexive (P.cong h (cancelˡ y w)))) (reflexive (P.cong k (inv-∙ y w x)))) (*-assoc (f y) (h w) (k (inv w ∙ (inv y ∙ x)))))) ⟩
  sum (λ y → sum (λ w → f y * (h w * k (inv w ∙ (inv y ∙ x)))))
    ≈⟨ Σ-cong (λ y → sym (*-distribˡ-sum (f y) (λ w → h w * k (inv w ∙ (inv y ∙ x))))) ⟩
  sum (λ y → f y * (h ✶ k) (inv y ∙ x)) ∎

identityˡ : ∀ f x → (δ ✶ f) x ≈ f x
identityˡ f x = trans (delta e (λ y → f (inv y ∙ x))) (reflexive (P.cong f (P.trans (P.cong (_∙ x) inv-e) (unitˡ x))))
  where inv-e : inv e ≡ e
        inv-e = P.trans (P.sym (unitʳ (inv e))) (invˡ e)

identityʳ : ∀ f x → (f ✶ δ) x ≈ f x
identityʳ f x = trans (Σ-cong (λ y → trans (*-comm (f y) _) (*-congʳ (reflexive (P.cong (λ b → if b then 1# else 0#) (does-⇔ to from (inv y ∙ x ≟ e) (y ≟ x))))))) (delta x f)
  where
  open import Counting.Finite using (does-⇔)
  to : ∀ {y} → inv y ∙ x ≡ e → y ≡ x
  to {y} h = P.trans (P.sym (unitʳ y)) (P.trans (P.cong (y ∙_) (P.sym h)) (cancelʳ y x))
  from : ∀ {y} → y ≡ x → inv y ∙ x ≡ e
  from P.refl = invˡ x
