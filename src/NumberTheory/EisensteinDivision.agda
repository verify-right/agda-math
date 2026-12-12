------------------------------------------------------------------------
-- Division with small remainder in the Eisenstein integers ℤ[ω]
--
-- ω² = −ω − 1, N(a + bω) = a² − ab + b².  For b with N(b) = n > 0 and
-- any a there are q, r with a = q b + r and 4 N(r) ≤ 3 N(b), hence
-- N(r) < N(b): ℤ[ω] is Euclidean.
--
-- Construction as for ℤ[i] (NumberTheory.GaussianDivision): write
-- a · conj b = u + v ω and round u/n, v/n to nearest integers, so the
-- errors e₁, e₂ satisfy |eᵢ| ≤ n/2.  Then N(r)·n = N(r · conj b)
-- = e₁² − e₁e₂ + e₂² ≤ m₁² + m₁m₂ + m₂² ≤ 3n²/4 with mᵢ = |eᵢ|.
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 1, §4, Proposition 1.4.2 (ℤ[ω] is
-- Euclidean).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.EisensteinDivision where

open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _-_; _+_; _*_; _≤_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Nat.Base as ℕ
open ℕ using (ℕ; suc)
import Data.Nat.Properties as ℕP
import Data.Nat.Tactic.RingSolver as ℕSolver
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)

import Ring.QuadraticOrder
module E = Ring.QuadraticOrder ℤP.+-*-commutativeRing (- + 1) (+ 1)
open E using (Q; _+ω_; re; im; _⊗_; conj; norm)
open import NumberTheory.GaussianDivision using (Round; round)

_⊝_ : Q → Q → Q
x ⊝ y = (re x - re y) +ω (im x - im y)

private
  N : ℤ → ℤ → ℤ
  N x y = x * x + (- + 1) * (x * y) + + 1 * (y * y)

  norm-conj : ∀ x y → norm (conj (x +ω y)) ≡ N x y
  norm-conj x y = law x y
    where
    law : ∀ x y → (x + (- + 1) * y) * (x + (- + 1) * y) + (- + 1) * ((x + (- + 1) * y) * (- y))
                  + + 1 * ((- y) * (- y)) ≡ x * x + (- + 1) * (x * y) + + 1 * (y * y)
    law = solve-∀

  -- e₁² − e₁ e₂ + e₂² ≤ m₁² + m₁ m₂ + m₂² when eᵢ = ±mᵢ.
  cross : ∀ e₁ e₂ m₁ m₂ → (e₁ ≡ + m₁) ⊎ (e₁ ≡ - + m₁) → (e₂ ≡ + m₂) ⊎ (e₂ ≡ - + m₂) →
          N e₁ e₂ ≤ + (m₁ ℕ.* m₁ ℕ.+ m₁ ℕ.* m₂ ℕ.+ m₂ ℕ.* m₂)
  cross e₁ e₂ m₁ m₂ s₁ s₂ = ℤP.≤-trans (step s₁ s₂) (ℤP.≤-reflexive (top m₁ m₂))
    where
    T : ℤ
    T = + m₁ * + m₁ + + m₁ * + m₂ + + m₂ * + m₂
    top : ∀ m₁ m₂ → + m₁ * + m₁ + + m₁ * + m₂ + + m₂ * + m₂ ≡ + (m₁ ℕ.* m₁ ℕ.+ m₁ ℕ.* m₂ ℕ.+ m₂ ℕ.* m₂)
    top m₁ m₂ = trans (cong₂ _+_ (trans (cong₂ _+_ (sym (ℤP.pos-* m₁ m₁)) (sym (ℤP.pos-* m₁ m₂)))
                                         (sym (ℤP.pos-+ (m₁ ℕ.* m₁) (m₁ ℕ.* m₂))))
                                  (sym (ℤP.pos-* m₂ m₂)))
                      (sym (ℤP.pos-+ (m₁ ℕ.* m₁ ℕ.+ m₁ ℕ.* m₂) (m₂ ℕ.* m₂)))
    -- Same signs: N = m₁² − m₁m₂ + m₂² ≤ T; opposite signs: N = T.
    same : ∀ a b → 0 ℕ.≤ a → N (+ a) (+ b) ≤ + a * + a + + a * + b + + b * + b
    same a b _ = ℤP.≤-trans (ℤP.≤-reflexive (law a b))
                   (ℤP.+-monoˡ-≤ (+ b * + b) (ℤP.+-monoʳ-≤ (+ a * + a)
                     (ℤP.≤-trans (ℤP.neg-≤-pos {a ℕ.* b} {a ℕ.* b}) (ℤP.≤-reflexive (ℤP.pos-* a b)))))
      where
      law : ∀ a b → N (+ a) (+ b) ≡ + a * + a + - (+ (a ℕ.* b)) + + b * + b
      law a b = trans (law′ (+ a) (+ b)) (cong (λ t → + a * + a + - t + + b * + b) (sym (ℤP.pos-* a b)))
        where
        law′ : ∀ x y → x * x + (- + 1) * (x * y) + + 1 * (y * y) ≡ x * x + - (x * y) + y * y
        law′ = solve-∀
    step : (e₁ ≡ + m₁) ⊎ (e₁ ≡ - + m₁) → (e₂ ≡ + m₂) ⊎ (e₂ ≡ - + m₂) → N e₁ e₂ ≤ T
    step (inj₁ refl) (inj₁ refl) = same m₁ m₂ ℕ.z≤n
    step (inj₂ refl) (inj₂ refl) = subst (_≤ T) (sym (flip (+ m₁) (+ m₂))) (same m₁ m₂ ℕ.z≤n)
      where
      flip : ∀ x y → (- x) * (- x) + (- + 1) * ((- x) * (- y)) + + 1 * ((- y) * (- y)) ≡ x * x + (- + 1) * (x * y) + + 1 * (y * y)
      flip = solve-∀
    step (inj₁ refl) (inj₂ refl) = ℤP.≤-reflexive (opp (+ m₁) (+ m₂))
      where
      opp : ∀ x y → x * x + (- + 1) * (x * (- y)) + + 1 * ((- y) * (- y)) ≡ x * x + x * y + y * y
      opp = solve-∀
    step (inj₂ refl) (inj₁ refl) = ℤP.≤-reflexive (opp (+ m₁) (+ m₂))
      where
      opp : ∀ x y → (- x) * (- x) + (- + 1) * ((- x) * y) + + 1 * (y * y) ≡ x * x + x * y + y * y
      opp = solve-∀

module Division (a b : Q) (k : ℕ) (nb : norm b ≡ + suc k) where

  private
    n = suc k
    w = a ⊗ conj b
    r₁ = round (re w) n
    r₂ = round (im w) n
    module R₁ = Round r₁
    module R₂ = Round r₂

  quotient : Q
  quotient = R₁.q +ω R₂.q

  remainder : Q
  remainder = a ⊝ (quotient ⊗ b)

  division-re : re a ≡ re (quotient ⊗ b) + re remainder
  division-re = law (re a) (re (quotient ⊗ b))
    where
    law : ∀ x y → x ≡ y + (x - y)
    law = solve-∀

  division-im : im a ≡ im (quotient ⊗ b) + im remainder
  division-im = law (im a) (im (quotient ⊗ b))
    where
    law : ∀ x y → x ≡ y + (x - y)
    law = solve-∀

  private
    e₁ = re w - R₁.q * + n
    e₂ = im w - R₂.q * + n

    rotate : remainder ⊗ conj b ≡ (e₁ +ω e₂)
    rotate = cong₂ _+ω_
      (trans (re-law (re a) (im a) (re b) (im b) R₁.q R₂.q) (cong (λ t → re w - R₁.q * t) nb))
      (trans (im-law (re a) (im a) (re b) (im b) R₁.q R₂.q) (cong (λ t → im w - R₂.q * t) nb))
      where
      re-law : ∀ a₁ a₂ b₁ b₂ q₁ q₂ → ((a₁ - (q₁ * b₁ - + 1 * (q₂ * b₂))) * (b₁ + (- + 1) * b₂) - + 1 * ((a₂ - (q₁ * b₂ + q₂ * b₁ + (- + 1) * (q₂ * b₂))) * (- b₂))) ≡ (a₁ * (b₁ + (- + 1) * b₂) - + 1 * (a₂ * (- b₂))) - q₁ * (b₁ * b₁ + (- + 1) * (b₁ * b₂) + + 1 * (b₂ * b₂))
      re-law = solve-∀
      im-law : ∀ a₁ a₂ b₁ b₂ q₁ q₂ → ((a₁ - (q₁ * b₁ - + 1 * (q₂ * b₂))) * (- b₂) + (a₂ - (q₁ * b₂ + q₂ * b₁ + (- + 1) * (q₂ * b₂))) * (b₁ + (- + 1) * b₂) + (- + 1) * ((a₂ - (q₁ * b₂ + q₂ * b₁ + (- + 1) * (q₂ * b₂))) * (- b₂))) ≡ (a₁ * (- b₂) + a₂ * (b₁ + (- + 1) * b₂) + (- + 1) * (a₂ * (- b₂))) - q₂ * (b₁ * b₁ + (- + 1) * (b₁ * b₂) + + 1 * (b₂ * b₂))
      im-law = solve-∀

    S = R₁.m ℕ.* R₁.m ℕ.+ R₁.m ℕ.* R₂.m ℕ.+ R₂.m ℕ.* R₂.m

    norm-times-n : norm remainder * + n ≤ + S
    norm-times-n = ℤP.≤-trans (ℤP.≤-reflexive eq) (cross e₁ e₂ R₁.m R₂.m R₁.signed R₂.signed)
      where
      eq : norm remainder * + n ≡ N e₁ e₂
      eq = begin
        norm remainder * + n             ≡⟨ cong (norm remainder *_) (sym nb) ⟩
        norm remainder * norm b          ≡⟨ cong (norm remainder *_) (sym (norm-conj (re b) (im b))) ⟩
        norm remainder * norm (conj b)   ≡⟨ sym (E.norm-* remainder (conj b)) ⟩
        norm (remainder ⊗ conj b)        ≡⟨ cong norm rotate ⟩
        N e₁ e₂                          ∎
        where open ≡-Reasoning

    small : 4 ℕ.* S ℕ.≤ 3 ℕ.* (n ℕ.* n)
    small = begin
      4 ℕ.* S
        ≡⟨ four R₁.m R₂.m ⟩
      (2 ℕ.* R₁.m) ℕ.* (2 ℕ.* R₁.m) ℕ.+ (2 ℕ.* R₁.m) ℕ.* (2 ℕ.* R₂.m) ℕ.+ (2 ℕ.* R₂.m) ℕ.* (2 ℕ.* R₂.m)
        ≤⟨ ℕP.+-mono-≤ (ℕP.+-mono-≤ (ℕP.*-mono-≤ R₁.bound R₁.bound) (ℕP.*-mono-≤ R₁.bound R₂.bound))
                       (ℕP.*-mono-≤ R₂.bound R₂.bound) ⟩
      n ℕ.* n ℕ.+ n ℕ.* n ℕ.+ n ℕ.* n
        ≡⟨ three (n ℕ.* n) ⟩
      3 ℕ.* (n ℕ.* n) ∎
      where
      open ℕP.≤-Reasoning
      four : ∀ x y → 4 ℕ.* (x ℕ.* x ℕ.+ x ℕ.* y ℕ.+ y ℕ.* y)
                     ≡ (2 ℕ.* x) ℕ.* (2 ℕ.* x) ℕ.+ (2 ℕ.* x) ℕ.* (2 ℕ.* y) ℕ.+ (2 ℕ.* y) ℕ.* (2 ℕ.* y)
      four = ℕSolver.solve-∀
      three : ∀ t → t ℕ.+ t ℕ.+ t ≡ 3 ℕ.* t
      three = ℕSolver.solve-∀

  -- 4 N(r) ≤ 3 N(b); hence N(r) < N(b).
  remainder-small : + 4 * norm remainder ≤ + 3 * norm b
  remainder-small = subst (λ t → + 4 * norm remainder ≤ + 3 * t) (sym nb)
    (ℤP.*-cancelʳ-≤-pos (+ 4 * norm remainder) (+ 3 * + n) (+ n) (begin
      + 4 * norm remainder * + n    ≡⟨ ℤP.*-assoc (+ 4) (norm remainder) (+ n) ⟩
      + 4 * (norm remainder * + n)  ≤⟨ ℤP.*-monoˡ-≤-nonNeg (+ 4) norm-times-n ⟩
      + 4 * + S                     ≡⟨ sym (ℤP.pos-* 4 S) ⟩
      + (4 ℕ.* S)                   ≤⟨ ℤ.+≤+ small ⟩
      + (3 ℕ.* (n ℕ.* n))           ≡⟨ trans (ℤP.pos-* 3 (n ℕ.* n)) (cong (+ 3 *_) (ℤP.pos-* n n)) ⟩
      + 3 * (+ n * + n)             ≡⟨ sym (ℤP.*-assoc (+ 3) (+ n) (+ n)) ⟩
      + 3 * + n * + n               ∎))
    where open ℤP.≤-Reasoning
