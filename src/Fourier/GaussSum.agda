{-# OPTIONS --safe --without-K #-}
-- The norm of a Gauss sum: G(χ, ψ)·G(χ′, ψ̄) = q.
--
-- F is a finite field with q elements, listed as Fin q with propositional
-- equality; inverses of nonzero elements are explicit (`inverse`). Values
-- lie in any commutative ring R. For
--   χ multiplicative, χ(0) = 0, χ(1) = 1, with Σ_t χ(t) = 0 (χ nontrivial),
--   χ′ with χ(y)χ′(y) = 1 for y ≠ 0 and χ′(0) = 0,
--   ψ additive, ψ(0) = 1, with Σ_y ψ(ay) = 0 for a ≠ 0 (ψ primitive),
-- the Gauss sum G(χ, ψ) = Σ_x χ(x)ψ(x) satisfies
--   G(χ, ψ) · Σ_y χ′(y)ψ(−y) = q·1                         (`gauss-norm`).
-- If χ′ = χ (χ quadratic), then G(χ, ψ)² = χ(−1)·q (`gauss-square`,
-- Mathlib `gaussSum_sq`), since Σ_y χ(y)ψ(−y) = χ(−1)·G(χ, ψ).
-- Proof: for y ≠ 0 substitute x = ty; the double sum becomes
-- Σ_t χ(t) Σ_{y ≠ 0} ψ((t − 1)y) = Σ_t χ(t)(q·[t = 1] − 1) = q − Σχ = q.
-- The two vanishing sums are hypotheses: over a domain they follow from
-- nontriviality (Mathlib `MulChar.sum_eq_zero_of_ne_one`,
-- `AddChar.sum_mulShift`, at the revision below), and in general from the explicit inverse
-- witnesses of `Fourier.CharacterSum.vanish`. Over rings that are not
-- fields the formula can fail: see `Ring.TruncatedGaussSum`.
-- Provenance: Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/NumberTheory/GaussSum.lean, `gaussSum_mul_gaussSum_eq_card`
--   (constructive counterpart: the domain and primitivity assumptions
--   become the two vanishing sums; χ′ need not be multiplicative).
--   Source of the quest item: lsernau/grh-lean
--   72fead102f663d5c7a407964a13dc0cf9d977207, grh/src/Lib/Weil/TameGaussSum.lean
--   (local Gauss sums, which use the finite-field identity).
-- Reference: K. Ireland, M. Rosen, A Classical Introduction to Modern
--   Number Theory, 2nd ed., Springer GTM 84, 1990, Chapter 8, §2
--   (Gauss sums over 𝔽_p, |g(χ)|² = p).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Fourier.GaussSum {c ℓ} (R : CommutativeRing c ℓ) {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ y → y ≢ 𝟘 → ∃ λ z → y ⊗ z ≡ 𝟙)
  where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
import Algebra.Properties.Ring
import Algebra.Properties.Group
open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Permutation using (permutation)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+; ∑-comm; sum-permute)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Matrix.Base semiring using (I; delta-right)
open import Matrix.CauchyBinet R using (I-diag; I-off)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; _:-_; con)
open import Data.Integer.Base using (+_)

private
  Field : CommutativeRing _ _
  Field = record { isCommutativeRing = isField }
  module F = CommutativeRing Field
  module FP = Algebra.Properties.Ring F.ring

record Characters : Set (c ⊔ ℓ) where
  field
    χ χ′ ψ : Fin q → Carrier
    χ-mul : ∀ x y → χ (x ⊗ y) ≈ χ x * χ y
    χ-one : χ 𝟙 ≈ 1#
    χ-zero : χ 𝟘 ≈ 0#
    χ′-zero : χ′ 𝟘 ≈ 0#
    χ-inverse : ∀ y → y ≢ 𝟘 → χ y * χ′ y ≈ 1#
    χ-sum : sum χ ≈ 0#
    ψ-add : ∀ x y → ψ (x ⊕ y) ≈ ψ x * ψ y
    ψ-zero : ψ 𝟘 ≈ 1#
    ψ-primitive : ∀ a → a ≢ 𝟘 → sum (λ y → ψ (a ⊗ y)) ≈ 0#

gauss : (Fin q → Carrier) → (Fin q → Carrier) → Carrier
gauss χ ψ = sum (λ x → χ x * ψ x)

-- q·1.
card : Carrier
card = sum {q} (λ _ → 1#)

------------------------------------------------------------------------
-- Field arithmetic

private
  -- (t − 1)·y = ty − y.
  shift : ∀ t y → (t ⊗ y) ⊕ (⊖ y) ≡ (t ⊕ (⊖ 𝟙)) ⊗ y
  shift t y = P.sym (P.trans (F.distribʳ y t (⊖ 𝟙)) (P.cong ((t ⊗ y) ⊕_) (FP.-1*x≈-x y)))

  one-of-shift : ∀ t → t ⊕ (⊖ 𝟙) ≡ 𝟘 → t ≡ 𝟙
  -- t = (t − 1) + 1.
  one-of-shift t e =
    P.trans (P.sym (F.+-identityʳ t)) (P.trans (P.cong (t ⊕_) (P.sym (F.-‿inverseˡ 𝟙)))
      (P.trans (P.sym (F.+-assoc t (⊖ 𝟙) 𝟙)) (P.trans (P.cong (_⊕ 𝟙) e) (F.+-identityˡ 𝟙))))

module _ (C : Characters) where
  open Characters C

  private
    -- e(y) = χ(y)χ′(y) is 1 off zero and 0 at zero.
    e : Fin q → Carrier
    e y = χ y * χ′ y

    e-zero : e 𝟘 ≈ 0#
    e-zero = trans (*-congʳ χ-zero) (zeroˡ _)

    e-split : ∀ y → e y + I y 𝟘 ≈ 1#
    e-split y with y ≟ 𝟘
    ... | yes P.refl = trans (+-cong e-zero (I-diag 𝟘)) (+-identityˡ 1#)
    ... | no ne = trans (+-cong (χ-inverse y ne) (I-off ne)) (+-identityʳ 1#)

    -- Σ_{y ≠ 0} g(y) + g(0) = Σ_y g(y).
    punctured : ∀ g → sum {q} (λ y → e y * g y) + g 𝟘 ≈ sum g
    punctured g = begin
      sum (λ y → e y * g y) + g 𝟘
        ≈⟨ +-congˡ (delta-right 𝟘 g) ⟨
      sum (λ y → e y * g y) + sum (λ y → g y * I y 𝟘)
        ≈⟨ ∑-distrib-+ {q} _ _ ⟨
      sum (λ y → e y * g y + g y * I y 𝟘)
        ≈⟨ sum-cong-≋ {q} (λ y → trans (solve 3 (λ a b x → a :* x :+ x :* b := (a :+ b) :* x) refl (e y) (I y 𝟘) (g y))
                                        (trans (*-congʳ (e-split y)) (*-identityˡ _))) ⟩
      sum g ∎

    a : Fin q → Fin q
    a t = t ⊕ (⊖ 𝟙)

    orthogonal : ∀ t → sum {q} (λ y → ψ (a t ⊗ y)) ≈ card * I t 𝟙
    orthogonal t with t ≟ 𝟙
    ... | yes P.refl = trans (sum-cong-≋ {q} (λ y → trans (reflexive (P.cong ψ (P.trans (P.cong (_⊗ y) (F.-‿inverseʳ 𝟙)) (F.zeroˡ y)))) ψ-zero))
                             (sym (trans (*-congˡ (I-diag 𝟙)) (*-identityʳ card)))
    ... | no ne = trans (ψ-primitive (a t) (λ z → ne (one-of-shift t z))) (sym (trans (*-congˡ (I-off ne)) (zeroʳ card)))

    inner : ∀ t → sum {q} (λ y → e y * ψ (a t ⊗ y)) ≈ card * I t 𝟙 - 1#
    inner t = begin
      X                     ≈⟨ solve 2 (λ x o → x := (x :+ o) :- o) refl X 1# ⟩
      (X + 1#) - 1#         ≈⟨ +-congʳ (trans (+-congˡ (sym ψ0)) (trans (punctured (λ y → ψ (a t ⊗ y))) (orthogonal t))) ⟩
      card * I t 𝟙 - 1#     ∎
      where
      X = sum {q} (λ y → e y * ψ (a t ⊗ y))
      ψ0 : ψ (a t ⊗ 𝟘) ≈ 1#
      ψ0 = trans (reflexive (P.cong ψ (F.zeroʳ (a t)))) ψ-zero

    -- For y ≠ 0, substitute x = ty.
    substitute : ∀ y → χ′ y * sum {q} (λ x → χ x * ψ (x ⊕ (⊖ y))) ≈ e y * sum {q} (λ t → χ t * ψ (a t ⊗ y))
    substitute y with y ≟ 𝟘
    ... | yes P.refl = trans (trans (*-congʳ χ′-zero) (zeroˡ _)) (sym (trans (*-congʳ e-zero) (zeroˡ _)))
    ... | no ne with inverse y ne
    ...   | z , yz = begin
      χ′ y * sum (λ x → χ x * ψ (x ⊕ (⊖ y)))
        ≈⟨ *-congˡ (sum-permute (λ x → χ x * ψ (x ⊕ (⊖ y))) π) ⟩
      χ′ y * sum (λ t → χ (t ⊗ y) * ψ ((t ⊗ y) ⊕ (⊖ y)))
        ≈⟨ *-congˡ (sum-cong-≋ {q} (λ t → *-cong (χ-mul t y) (reflexive (P.cong ψ (shift t y))))) ⟩
      χ′ y * sum (λ t → (χ t * χ y) * ψ (a t ⊗ y))
        ≈⟨ *-distribˡ-sum {q} (χ′ y) _ ⟩
      sum (λ t → χ′ y * ((χ t * χ y) * ψ (a t ⊗ y)))
        ≈⟨ sum-cong-≋ {q} (λ t → solve 4 (λ c′ x b p → c′ :* ((x :* b) :* p) := (b :* c′) :* (x :* p)) refl (χ′ y) (χ t) (χ y) (ψ (a t ⊗ y))) ⟩
      sum (λ t → e y * (χ t * ψ (a t ⊗ y)))
        ≈⟨ *-distribˡ-sum {q} (e y) _ ⟨
      e y * sum (λ t → χ t * ψ (a t ⊗ y)) ∎
      where
      π = permutation (λ t → t ⊗ y) (λ x → x ⊗ z)
        (λ x → P.trans (F.*-assoc x z y) (P.trans (P.cong (x ⊗_) (P.trans (F.*-comm z y) yz)) (F.*-identityʳ x)))
        (λ t → P.trans (F.*-assoc t y z) (P.trans (P.cong (t ⊗_) yz) (F.*-identityʳ t)))

    expand : ∀ y → gauss χ ψ * (χ′ y * ψ (⊖ y)) ≈ χ′ y * sum {q} (λ x → χ x * ψ (x ⊕ (⊖ y)))
    expand y = begin
      gauss χ ψ * (χ′ y * ψ (⊖ y))
        ≈⟨ *-distribʳ-sum {q} _ _ ⟩
      sum (λ x → (χ x * ψ x) * (χ′ y * ψ (⊖ y)))
        ≈⟨ sum-cong-≋ {q} (λ x → trans (solve 4 (λ u p c′ r → (u :* p) :* (c′ :* r) := c′ :* (u :* (p :* r))) refl (χ x) (ψ x) (χ′ y) (ψ (⊖ y)))
                                       (*-congˡ (*-congˡ (sym (ψ-add x (⊖ y)))))) ⟩
      sum (λ x → χ′ y * (χ x * ψ (x ⊕ (⊖ y))))
        ≈⟨ *-distribˡ-sum {q} (χ′ y) _ ⟨
      χ′ y * sum (λ x → χ x * ψ (x ⊕ (⊖ y))) ∎

    finish : sum {q} (λ t → χ t * (card * I t 𝟙 - 1#)) ≈ card
    finish = begin
      S                                                 ≈⟨ trans (+-congˡ χ-sum) (+-identityʳ S) ⟨
      S + sum χ                                         ≈⟨ ∑-distrib-+ {q} _ _ ⟨
      sum (λ t → χ t * (card * I t 𝟙 - 1#) + χ t)       ≈⟨ sum-cong-≋ {q} (λ t → trans (+-congˡ (sym (*-identityʳ (χ t))))
                                                             (solve 4 (λ x n i o → x :* (n :* i :- o) :+ x :* o := (x :* n) :* i) refl (χ t) card (I t 𝟙) 1#)) ⟩
      sum (λ t → (χ t * card) * I t 𝟙)                  ≈⟨ delta-right 𝟙 (λ t → χ t * card) ⟩
      χ 𝟙 * card                                        ≈⟨ trans (*-congʳ χ-one) (*-identityˡ card) ⟩
      card                                              ∎
      where S = sum {q} (λ t → χ t * (card * I t 𝟙 - 1#))

  gauss-norm : gauss χ ψ * sum {q} (λ y → χ′ y * ψ (⊖ y)) ≈ card
  gauss-norm = begin
    gauss χ ψ * sum (λ y → χ′ y * ψ (⊖ y))
      ≈⟨ *-distribˡ-sum {q} _ _ ⟩
    sum (λ y → gauss χ ψ * (χ′ y * ψ (⊖ y)))
      ≈⟨ sum-cong-≋ {q} (λ y → trans (expand y) (substitute y)) ⟩
    sum (λ y → e y * sum (λ t → χ t * ψ (a t ⊗ y)))
      ≈⟨ sum-cong-≋ {q} (λ y → *-distribˡ-sum {q} (e y) _) ⟩
    sum (λ y → sum (λ t → e y * (χ t * ψ (a t ⊗ y))))
      ≈⟨ ∑-comm {q} {q} (λ y t → e y * (χ t * ψ (a t ⊗ y))) ⟩
    sum (λ t → sum (λ y → e y * (χ t * ψ (a t ⊗ y))))
      ≈⟨ sum-cong-≋ {q} (λ t → trans (sum-cong-≋ {q} (λ y → solve 3 (λ u x p → u :* (x :* p) := x :* (u :* p)) refl (e y) (χ t) (ψ (a t ⊗ y))))
                                      (sym (*-distribˡ-sum {q} (χ t) _))) ⟩
    sum (λ t → χ t * sum (λ y → e y * ψ (a t ⊗ y)))
      ≈⟨ sum-cong-≋ {q} (λ t → *-congˡ (inner t)) ⟩
    sum (λ t → χ t * (card * I t 𝟙 - 1#))
      ≈⟨ finish ⟩
    card ∎

------------------------------------------------------------------------
-- Quadratic characters: G(χ, ψ)² = χ(−1)·q

module _ (C : Characters) (quadratic : ∀ y → Characters.χ′ C y ≈ Characters.χ C y) where
  open Characters C

  private
    module FG = Algebra.Properties.Group F.+-group

    -- χ(−y) = χ(−1)χ(y), and y ↦ −y permutes F.
    reflect : sum {q} (λ y → χ′ y * ψ (⊖ y)) ≈ χ (⊖ 𝟙) * gauss χ ψ
    reflect = begin
      sum (λ y → χ′ y * ψ (⊖ y))
        ≈⟨ sum-permute (λ y → χ′ y * ψ (⊖ y)) (permutation ⊖_ ⊖_ FG.⁻¹-involutive FG.⁻¹-involutive) ⟩
      sum (λ y → χ′ (⊖ y) * ψ (⊖ (⊖ y)))
        ≈⟨ sum-cong-≋ {q} (λ y → *-cong (trans (quadratic (⊖ y)) (trans (reflexive (P.cong χ (P.sym (FP.-1*x≈-x y)))) (χ-mul (⊖ 𝟙) y)))
                                         (reflexive (P.cong ψ (FG.⁻¹-involutive y)))) ⟩
      sum (λ y → (χ (⊖ 𝟙) * χ y) * ψ y)
        ≈⟨ sum-cong-≋ {q} (λ y → *-assoc _ _ _) ⟩
      sum (λ y → χ (⊖ 𝟙) * (χ y * ψ y))
        ≈⟨ *-distribˡ-sum {q} (χ (⊖ 𝟙)) _ ⟨
      χ (⊖ 𝟙) * gauss χ ψ ∎

    -- χ(−1)² = 1; if −1 = 0 then F is the zero ring and 1 ≈ 0 in R.
    sign : χ (⊖ 𝟙) * χ (⊖ 𝟙) ≈ 1#
    sign with ⊖ 𝟙 ≟ 𝟘
    ... | no ne = trans (*-congˡ (sym (quadratic _))) (χ-inverse _ ne)
    ... | yes z = trans (*-congˡ (trans (reflexive (P.cong χ z)) χ-zero)) (trans (zeroʳ _) (sym one≈zero))
      where
      one≈zero : 1# ≈ 0#
      one≈zero = trans (sym χ-one) (trans (reflexive (P.cong χ (P.trans (P.sym (FG.⁻¹-involutive 𝟙)) (P.trans (P.cong ⊖_ z) FG.ε⁻¹≈ε)))) χ-zero)

  gauss-square : gauss χ ψ * gauss χ ψ ≈ χ (⊖ 𝟙) * card
  gauss-square = begin
    G * G                         ≈⟨ trans (*-congʳ sign) (*-identityˡ _) ⟨
    (s * s) * (G * G)             ≈⟨ solve 2 (λ s g → (s :* s) :* (g :* g) := s :* (g :* (s :* g))) refl s G ⟩
    s * (G * (s * G))             ≈⟨ *-congˡ (*-congˡ reflect) ⟨
    s * (G * sum (λ y → χ′ y * ψ (⊖ y)))  ≈⟨ *-congˡ (gauss-norm C) ⟩
    s * card                      ∎
    where
    G = gauss χ ψ
    s = χ (⊖ 𝟙)
