{-# OPTIONS --safe --without-K #-}
-- Flooring to the grid uℤ is a rounding in the sense of
-- `Algebra.RoundedConvolution.Rounding`.
--
-- For a step u > 0 with inverse σ (u·σ = 1), ρ(x)ⱼ = u·⌊σ·xⱼ⌋. For x ≥ 0:
--   0 ≤ ρ(x)ⱼ ≤ xⱼ  and  xⱼ − ρ(x)ⱼ ≤ u,
-- so the prefix loss over s coefficients is at most s·u (`floor-rounding`).
-- With u = 1/S this is the loss bound s/S assumed in RoundedConvolution.
-- Uses `Rational.Floor`.
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _*_; _+_; _-_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
module Rational.FloorRounding (u σ : ℚ) (u≥0 : 0ℚ ≤ u) (σ≥0 : 0ℚ ≤ σ) (inverse : u * σ ≡ 1ℚ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Integer.Base as ℤ
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Rational using (ordered)
open import Algebra.RoundedConvolution QP.+-*-commutativeRing ordered using (Rounding)
open import Algebra.RangeSum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum; sum-const)
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring QP.+-*-commutativeRing) using (_×_)
open import Algebra.IntegerRational using (ι; +-homo)
open import Rational.Floor using (floor-below; floor-above; floor-nonneg; ι-mono)
open QP.≤-Reasoning
open import Probability.Order using (Ordered)

ρ : (ℕ → ℚ) → ℕ → ℚ
ρ x j = u * ι (ℚ.floor (σ * x j))

private
  open Ordered ordered using (*-mono-nonneg)

  cancel : ∀ y → u * (σ * y) ≡ y
  cancel y = P.trans (P.sym (QP.*-assoc u σ y)) (P.trans (P.cong (_* y) inverse) (QP.*-identityˡ y))

  scaled-nonneg : ∀ {a} → 0ℚ ≤ a → 0ℚ ≤ u * a
  scaled-nonneg {a} h = QP.≤-trans (QP.≤-reflexive (P.sym (QP.*-zeroʳ u))) (*-mono-nonneg u≥0 h)

  nonneg′ : ∀ y → 0ℚ ≤ y → 0ℚ ≤ u * ι (ℚ.floor (σ * y))
  nonneg′ y y≥0 = scaled-nonneg (ι-mono (floor-nonneg _
    (QP.≤-trans (QP.≤-reflexive (P.sym (QP.*-zeroʳ σ))) (*-mono-nonneg σ≥0 y≥0))))

  below′ : ∀ y → u * ι (ℚ.floor (σ * y)) ≤ y
  below′ y = begin
    u * ι (ℚ.floor (σ * y)) ≤⟨ *-mono-nonneg u≥0 (floor-below (σ * y)) ⟩
    u * (σ * y) ≡⟨ cancel y ⟩
    y ∎

  above′ : ∀ y → y ≤ u * ι (ℚ.floor (σ * y)) + u
  above′ y = begin
    y ≡⟨ P.sym (cancel y) ⟩
    u * (σ * y) ≤⟨ *-mono-nonneg u≥0 (QP.<⇒≤ (floor-above (σ * y))) ⟩
    u * ι (ℚ.floor (σ * y) ℤ.+ ℤ.+ 1) ≡⟨ P.cong (u *_) (+-homo (ℚ.floor (σ * y)) (ℤ.+ 1)) ⟩
    u * (ι (ℚ.floor (σ * y)) + 1ℚ) ≡⟨ QP.*-distribˡ-+ u _ 1ℚ ⟩
    u * ι (ℚ.floor (σ * y)) + u * 1ℚ ≡⟨ P.cong (_+_ (u * ι (ℚ.floor (σ * y)))) (QP.*-identityʳ u) ⟩
    u * ι (ℚ.floor (σ * y)) + u ∎

  -- p ≤ q + r ⇒ p − q ≤ r
  shift : ∀ {p q r} → p ≤ q + r → p - q ≤ r
  shift {p} {q} {r} h = QP.≤-trans (QP.+-monoˡ-≤ (ℚ.- q) h) (QP.≤-reflexive (begin-equality′))
    where
    begin-equality′ : q + r - q ≡ r
    begin-equality′ = P.trans (P.cong (_- q) (QP.+-comm q r)) (P.trans (QP.+-assoc r q (ℚ.- q))
      (P.trans (P.cong (r +_) (QP.+-inverseʳ q)) (QP.+-identityʳ r)))

  sum-mono : ∀ n {f g : ℕ → ℚ} → (∀ j → f j ≤ g j) → sum n f ≤ sum n g
  sum-mono zero h = QP.≤-refl
  sum-mono (suc n) h = QP.+-mono-≤ (h 0) (sum-mono n (λ j → h (suc j)))

floor-rounding : ∀ s → Rounding s (s × u)
floor-rounding s = record
  { ρ = ρ
  ; nonneg = λ x h j → nonneg′ (x j) (h j)
  ; below = λ x _ j → below′ (x j)
  ; loss = λ x _ → QP.≤-trans (sum-mono s (λ j → shift (above′ (x j)))) (QP.≤-reflexive (sum-const s u)) }
