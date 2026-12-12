------------------------------------------------------------------------
-- Division with small remainder in the Gaussian integers ℤ[i]
--
-- For a, b ∈ ℤ[i] with N(b) = n > 0 there are q, r with a = q b + r and
-- 2 N(r) ≤ N(b).  In particular N(r) < N(b), so ℤ[i] is a Euclidean
-- domain for the norm.
--
-- Construction: write a · conj b = u + v i and round u/n and v/n to
-- nearest integers q₁, q₂, so that |u − q₁ n| ≤ n/2 and |v − q₂ n| ≤ n/2.
-- With q = q₁ + q₂ i and r = a − q b,
--
--   N(r) · n = N(r · conj b) = (u − q₁ n)² + (v − q₂ n)² ≤ n²/2,
--
-- by multiplicativity of the norm (Ring.QuadraticExtension.norm-*).
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 1, §4, Proposition 1.4.1 (ℤ[i] is
-- Euclidean).  Mathlib: `GaussianInt.instEuclideanDomain`, with the
-- rounding in `GaussianInt.norm_mod_lt`.  This module gives the
-- quotient and remainder as functions, with the sharper bound 2N(r) ≤ N(b).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.GaussianDivision where

open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _-_; _+_; _*_; _⊖_; _≤_)
open import Data.Integer.Properties as ℤP
  using (+-*-commutativeRing; pos-*; pos-+; [+m]-[+n]≡m⊖n; ⊖-≤; *-cancelʳ-≤-pos)
open import Data.Integer.DivMod using (_%ℕ_; _/ℕ_; a≡a%ℕn+[a/ℕn]*n; n%ℕd<d)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Nat.Base as ℕ
open ℕ using (ℕ; suc)
import Data.Nat.Properties as ℕP
import Data.Nat.Tactic.RingSolver as ℕSolver
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)

import Ring.QuadraticExtension
module G = Ring.QuadraticExtension +-*-commutativeRing (- + 1)
open G using (Q; _+√_; re; im; _⊗_; conj; norm)

------------------------------------------------------------------------
-- Rounding u/n to the nearest integer

-- q with u − q n = ±m and 2m ≤ n.
record Round (u : ℤ) (n : ℕ) : Set where
  field
    q      : ℤ
    m      : ℕ
    square : (u - q * + n) * (u - q * + n) ≡ + (m ℕ.* m)
    bound  : 2 ℕ.* m ℕ.≤ n
    signed : (u - q * + n ≡ + m) ⊎ (u - q * + n ≡ - + m)

private
  shift₀ : ∀ r q n → r + q * n - q * n ≡ r
  shift₀ = solve-∀

  shift₁ : ∀ r q n → r + q * n - (q + + 1) * n ≡ r - n
  shift₁ = solve-∀

  neg-square : ∀ x → (- x) * (- x) ≡ x * x
  neg-square = solve-∀

  double : ∀ k → 2 ℕ.* k ≡ k ℕ.+ k
  double = ℕSolver.solve-∀

  -- If n < 2r and r ≤ n then 2(n − r) ≤ n.
  upper-half : ∀ r n → r ℕ.≤ n → ¬ (2 ℕ.* r ℕ.≤ n) → 2 ℕ.* (n ℕ.∸ r) ℕ.≤ n
  upper-half r n r≤n ¬p = begin
      2 ℕ.* k        ≡⟨ double k ⟩
      k ℕ.+ k        ≤⟨ ℕP.+-monoʳ-≤ k (ℕP.<⇒≤ k<r) ⟩
      k ℕ.+ r        ≡⟨ ℕP.m∸n+n≡m r≤n ⟩
      n              ∎
    where
    open ℕP.≤-Reasoning
    k = n ℕ.∸ r
    k<r : k ℕ.< r
    k<r = ℕP.+-cancelʳ-< r k r
            (subst₂ ℕ._<_ (sym (ℕP.m∸n+n≡m r≤n)) (double r) (ℕP.≰⇒> ¬p))

  round′ : ∀ u n r₀ q₀ → u ≡ + r₀ + q₀ * + n → r₀ ℕ.≤ n →
           Dec (2 ℕ.* r₀ ℕ.≤ n) → Round u n
  round′ u n r₀ q₀ eq _ (yes p) = record
    { q = q₀ ; m = r₀ ; bound = p ; signed = inj₁ e
    ; square = trans (cong (λ x → x * x) e) (sym (pos-* r₀ r₀)) }
    where
    e : u - q₀ * + n ≡ + r₀
    e = trans (cong (λ x → x - q₀ * + n) eq) (shift₀ (+ r₀) q₀ (+ n))
  round′ u n r₀ q₀ eq r₀≤n (no ¬p) = record
    { q = q₀ + + 1 ; m = n ℕ.∸ r₀ ; bound = upper-half r₀ n r₀≤n ¬p ; signed = inj₂ e
    ; square = trans (cong (λ x → x * x) e)
                 (trans (neg-square (+ (n ℕ.∸ r₀))) (sym (pos-* (n ℕ.∸ r₀) (n ℕ.∸ r₀)))) }
    where
    e : u - (q₀ + + 1) * + n ≡ - + (n ℕ.∸ r₀)
    e = trans (cong (λ x → x - (q₀ + + 1) * + n) eq)
          (trans (shift₁ (+ r₀) q₀ (+ n))
            (trans ([+m]-[+n]≡m⊖n r₀ n) (⊖-≤ r₀≤n)))

round : ∀ u n .{{_ : ℕ.NonZero n}} → Round u n
round u n = round′ u n (u %ℕ n) (u /ℕ n) (a≡a%ℕn+[a/ℕn]*n u n)
                   (ℕP.<⇒≤ (n%ℕd<d u n)) (2 ℕ.* (u %ℕ n) ℕP.≤? n)

------------------------------------------------------------------------
-- Division

_⊝_ : Q → Q → Q
x ⊝ y = (re x - re y) +√ (im x - im y)

module Division (a b : Q) (k : ℕ) (nb : norm b ≡ + suc k) where

  private
    n = suc k
    w = a ⊗ conj b
    r₁ = round (re w) n
    r₂ = round (im w) n
    module R₁ = Round r₁
    module R₂ = Round r₂

  quotient : Q
  quotient = R₁.q +√ R₂.q

  remainder : Q
  remainder = a ⊝ (quotient ⊗ b)

  -- a = q b + r, componentwise.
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

    -- r · conj b = (u − q₁ n) + (v − q₂ n) i, where n = N(b).
    rotate : remainder ⊗ conj b ≡ (e₁ +√ e₂)
    rotate = cong₂ _+√_
      (trans (re-law (re a) (im a) (re b) (im b) R₁.q R₂.q)
             (cong (λ t → re w - R₁.q * t) nb))
      (trans (im-law (re a) (im a) (re b) (im b) R₁.q R₂.q)
             (cong (λ t → im w - R₂.q * t) nb))
      where
      re-law : ∀ a₁ a₂ b₁ b₂ q₁ q₂ →
        (a₁ - (q₁ * b₁ + (- + 1) * (q₂ * b₂))) * b₁
          + (- + 1) * ((a₂ - (q₁ * b₂ + q₂ * b₁)) * (- b₂))
        ≡ (a₁ * b₁ + (- + 1) * (a₂ * (- b₂)))
          - q₁ * (b₁ * b₁ - (- + 1) * (b₂ * b₂))
      re-law = solve-∀
      im-law : ∀ a₁ a₂ b₁ b₂ q₁ q₂ →
        (a₁ - (q₁ * b₁ + (- + 1) * (q₂ * b₂))) * (- b₂)
          + (a₂ - (q₁ * b₂ + q₂ * b₁)) * b₁
        ≡ (a₁ * (- b₂) + a₂ * b₁)
          - q₂ * (b₁ * b₁ - (- + 1) * (b₂ * b₂))
      im-law = solve-∀

    sum-squares : ∀ x y → norm (x +√ y) ≡ x * x + y * y
    sum-squares x y = law x y
      where
      law : ∀ x y → x * x - (- + 1) * (y * y) ≡ x * x + y * y
      law = solve-∀

    s = R₁.m ℕ.* R₁.m ℕ.+ R₂.m ℕ.* R₂.m

    norm-times-n : norm remainder * + n ≡ + s
    norm-times-n = begin
      norm remainder * + n                ≡⟨ cong (norm remainder *_) (sym nb) ⟩
      norm remainder * norm b             ≡⟨ cong (norm remainder *_) (sym (G.norm-conj b)) ⟩
      norm remainder * norm (conj b)      ≡⟨ sym (G.norm-* remainder (conj b)) ⟩
      norm (remainder ⊗ conj b)           ≡⟨ cong norm rotate ⟩
      norm (e₁ +√ e₂)                     ≡⟨ sum-squares e₁ e₂ ⟩
      e₁ * e₁ + e₂ * e₂                   ≡⟨ cong₂ _+_ R₁.square R₂.square ⟩
      + (R₁.m ℕ.* R₁.m) + + (R₂.m ℕ.* R₂.m) ≡⟨ sym (pos-+ (R₁.m ℕ.* R₁.m) (R₂.m ℕ.* R₂.m)) ⟩
      + s                                 ∎
      where open ≡-Reasoning

    small : 2 ℕ.* s ℕ.≤ n ℕ.* n
    small = ℕP.*-cancelˡ-≤ 2 (begin
      2 ℕ.* (2 ℕ.* s)
        ≡⟨ four R₁.m R₂.m ⟩
      (2 ℕ.* R₁.m) ℕ.* (2 ℕ.* R₁.m) ℕ.+ (2 ℕ.* R₂.m) ℕ.* (2 ℕ.* R₂.m)
        ≤⟨ ℕP.+-mono-≤ (ℕP.*-mono-≤ R₁.bound R₁.bound) (ℕP.*-mono-≤ R₂.bound R₂.bound) ⟩
      n ℕ.* n ℕ.+ n ℕ.* n
        ≡⟨ sym (double (n ℕ.* n)) ⟩
      2 ℕ.* (n ℕ.* n) ∎)
      where
      open ℕP.≤-Reasoning
      four : ∀ x y → 2 ℕ.* (2 ℕ.* (x ℕ.* x ℕ.+ y ℕ.* y))
                     ≡ (2 ℕ.* x) ℕ.* (2 ℕ.* x) ℕ.+ (2 ℕ.* y) ℕ.* (2 ℕ.* y)
      four = ℕSolver.solve-∀

  -- 2 N(r) ≤ N(b); hence N(r) < N(b).
  remainder-small : + 2 * norm remainder ≤ norm b
  remainder-small = subst (+ 2 * norm remainder ≤_) (sym nb)
    (*-cancelʳ-≤-pos (+ 2 * norm remainder) (+ n) (+ n) (begin
      + 2 * norm remainder * + n   ≡⟨ ℤP.*-assoc (+ 2) (norm remainder) (+ n) ⟩
      + 2 * (norm remainder * + n) ≡⟨ cong (+ 2 *_) norm-times-n ⟩
      + 2 * + s                    ≡⟨ sym (pos-* 2 s) ⟩
      + (2 ℕ.* s)                  ≤⟨ ℤ.+≤+ small ⟩
      + (n ℕ.* n)                  ≡⟨ pos-* n n ⟩
      + n * + n                    ∎))
    where open ℤP.≤-Reasoning
