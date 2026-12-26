------------------------------------------------------------------------
-- 2-typical Witt vectors of length two form a ring over every ring
--
-- For p = 2 the carry polynomial of Algebra.WittTwo is P₂(x, y) = x y,
-- so on pairs over any commutative ring R
--
--   (a₀, a₁) ⊕ (b₀, b₁) = (a₀ + b₀, a₁ + b₁ − a₀ b₀),
--   (a₀, a₁) ⊗ (b₀, b₁) = (a₀ b₀, a₀² b₁ + b₀² a₁ + 2 a₁ b₁),
--   ⊖ (a₀, a₁)          = (−a₀, −a₁ − a₀²).
--
-- Every ring law is a polynomial identity with integer coefficients, so
-- it holds in every commutative ring (`witt-ring`); no 2-torsion-freeness
-- is needed, unlike the general-p argument of Algebra.WittTwo
-- (`TorsionFree`).  The ring is Algebra.WittPairs for the carry x y.  In characteristic 2, Frobenius (a₀², a₁²) is additive and
-- x ⊕ x = V(F x) (`CharTwo.F-⊕`, `CharTwo.double`).  The ghost map w(a₀, a₁) = (a₀, a₀² + 2a₁) is a ring
-- homomorphism to R × R (`ghost-⊕`, `ghost-⊗`).  The Teichmüller lift
-- [a] = (a, 0) is multiplicative (`teich-⊗`) and Verschiebung
-- V(a₀, a₁) = (0, a₀) is additive (`V-⊕`).  Over R = 𝔽₂ this is
-- ℤ/4: (a₀, a₁) ↦ a₀ + 2a₁ (Teichmüller digits).
--
-- Reference: J. Rabinoff, "The theory of Witt vectors", arXiv:1409.7445,
-- §2–3 (Witt polynomials, length-two formulas).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Algebra.WittTwoTwo {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Algebra.WittPairs R public using (W; ⟨_,_⟩; w₀; w₁; _≋_)
open import Algebra.WittPairs R using (IsCarry; Cocycle; module Ring)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con; Polynomial)

two : Carrier
two = 1# + 1#

private
  T : ∀ {n} → Polynomial n
  T {n} = con {n} (+ 1) :+ con (+ 1)

isCarry : IsCarry two (λ a → a * a) _*_
isCarry = record
  { Φ-cong = λ p → *-cong p p
  ; Φ-* = solve 2 (λ a b → (a :* b) :* (a :* b) := a :* a :* (b :* b)) refl
  ; Φ-1 = *-identityˡ 1#
  ; Φ-+ = solve 2 (λ a b → (a :+ b) :* (a :+ b) := a :* a :+ b :* b :+ T :* (a :* b)) refl
  ; P-cong = *-cong ; P-comm = *-comm ; P-zero = zeroˡ
  ; P-scale = solve 3 (λ c a b → (c :* a) :* (c :* b) := c :* c :* (a :* b)) refl
  }

cocycle : Cocycle _*_
cocycle = solve 3 (λ a b c → a :* b :+ (a :+ b) :* c := b :* c :+ a :* (b :+ c)) refl

open Ring isCarry cocycle public

⊖-formula : ∀ a₀ a₁ → (⊖ ⟨ a₀ , a₁ ⟩) ≋ ⟨ - a₀ , - a₁ - a₀ * a₀ ⟩
⊖-formula a₀ a₁ = refl , solve 2 (λ a b → :- b :+ (:- a) :* a := :- b :- a :* a) refl a₀ a₁

------------------------------------------------------------------------
-- Characteristic 2: Frobenius, and V F = 2

module CharTwo (two≈0 : two ≈ 0#) where

  F : W → W
  F ⟨ a₀ , a₁ ⟩ = ⟨ a₀ * a₀ , a₁ * a₁ ⟩

  private
    ADD : ∀ {n} → Polynomial n → Polynomial n → Polynomial n → Polynomial n → Polynomial n
    ADD a₀ a₁ b₀ b₁ = a₁ :+ b₁ :- a₀ :* b₀

    -- x + two·y ≈ x
    drop : ∀ x y → x + two * y ≈ x
    drop x y = trans (+-cong refl (trans (*-cong two≈0 refl) (zeroˡ y))) (+-identityʳ x)

    -- - x ≈ x (from 2x = 0)
    neg-self : ∀ x → - x ≈ x
    neg-self x = trans (sym (drop (- x) x))
      (solve 1 (λ x → :- x :+ T :* x := x) refl x)

  -- Frobenius is additive on W₂ over a ring of characteristic 2.
  F-⊕ : ∀ x y → F (x ⊕ y) ≋ (F x ⊕ F y)
  F-⊕ ⟨ a₀ , a₁ ⟩ ⟨ b₀ , b₁ ⟩ =
    trans (solve 2 (λ a b → (a :+ b) :* (a :+ b) := a :* a :+ b :* b :+ T :* (a :* b)) refl a₀ b₀)
          (drop _ (a₀ * b₀)) ,
    trans (solve 4 (λ a₀ a₁ b₀ b₁ →
              ADD a₀ a₁ b₀ b₁ :* ADD a₀ a₁ b₀ b₁
              := ADD (a₀ :* a₀) (a₁ :* a₁) (b₀ :* b₀) (b₁ :* b₁)
                 :+ T :* (a₁ :* b₁ :- a₁ :* (a₀ :* b₀) :- b₁ :* (a₀ :* b₀) :+ (a₀ :* a₀) :* (b₀ :* b₀)))
              refl a₀ a₁ b₀ b₁)
          (drop _ _)

  -- x ⊕ x = V (F x): doubling is Frobenius followed by Verschiebung.
  double : ∀ x → (x ⊕ x) ≋ V (F x)
  double ⟨ a₀ , a₁ ⟩ =
    trans (solve 1 (λ a → a :+ a := con (+ 0) :+ T :* a) refl a₀)
          (trans (drop 0# a₀) refl) ,
    trans (solve 2 (λ a₀ a₁ → ADD a₀ a₁ a₀ a₁ := :- (a₀ :* a₀) :+ T :* a₁) refl a₀ a₁)
          (trans (drop (- (a₀ * a₀)) a₁) (neg-self (a₀ * a₀)))
