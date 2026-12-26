{-# OPTIONS --safe --without-K #-}
-- Finite sums Σ_{j ≤ m} f(j) over ℕ and their basic laws: congruence,
-- additivity, scalars, index shift and exchange of order.
module Combinatorics.SumUpTo where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as NP
import Algebra.BoundedSum as Bounded
open Bounded using (IsSum)
open import Relation.Binary.PropositionalEquality

-- Σ_{j ≤ m} f j.
Σ≤ : ℕ → (ℕ → ℕ) → ℕ
Σ≤ zero f = f 0
Σ≤ (suc m) f = Σ≤ m f + f (suc m)

-- These are the sums over j < m+1, so their laws are those of `Algebra.BoundedSum`.
private
  below : ℕ → (ℕ → ℕ) → ℕ
  below zero f = 0
  below (suc m) f = Σ≤ m f

  below-sum : IsSum NP.+-0-monoid below
  below-sum = record { at-zero = λ _ → refl ; at-suc = λ { zero f → refl ; (suc m) f → refl } }

  module Σ = Bounded.CommutativeLaws NP.+-0-commutativeMonoid below-sum

  linear : ∀ (φ : ℕ → ℕ) → φ 0 ≡ 0 → (∀ a b → φ (a + b) ≡ φ a + φ b) → ∀ m f → Σ≤ m (λ j → φ (f j)) ≡ φ (Σ≤ m f)
  linear φ φ-0 φ-+ m f = sym (Bounded.hom NP.+-0-monoid NP.+-0-monoid below-sum below-sum
    (record { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = cong φ } ; homo = φ-+ } ; ε-homo = φ-0 })
    (suc m) f)

Σ-cong : ∀ m {f g : ℕ → ℕ} → (∀ j → f j ≡ g j) → Σ≤ m f ≡ Σ≤ m g
Σ-cong m e = Σ.cong (suc m) (λ j _ → e j)

Σ-+ : ∀ m (f g : ℕ → ℕ) → Σ≤ m (λ j → f j + g j) ≡ Σ≤ m f + Σ≤ m g
Σ-+ m = Σ.∙-homo (suc m)

Σ-* : ∀ m a (f : ℕ → ℕ) → Σ≤ m (λ j → a * f j) ≡ a * Σ≤ m f
Σ-* m a = linear (a *_) (NP.*-zeroʳ a) (NP.*-distribˡ-+ a) m

Σ-shift : ∀ m (f : ℕ → ℕ) → Σ≤ (suc m) f ≡ f 0 + Σ≤ m (λ j → f (suc j))
Σ-shift m = Σ.head (suc m)

Σ-zero : ∀ m → Σ≤ m (λ _ → 0) ≡ 0
Σ-zero m = Σ.vanishes (suc m) (λ _ _ → refl)

-- Σ_{j ≤ m} Σ_{k ≤ m'} f j k = Σ_{k ≤ m'} Σ_{j ≤ m} f j k.
Σ-swap : ∀ m m' (f : ℕ → ℕ → ℕ) → Σ≤ m (λ j → Σ≤ m' (f j)) ≡ Σ≤ m' (λ k → Σ≤ m (λ j → f j k))
Σ-swap m m' = Σ.swap (suc m) (suc m')

Σ-*ʳ : ∀ m a (f : ℕ → ℕ) → Σ≤ m (λ j → f j * a) ≡ Σ≤ m f * a
Σ-*ʳ m a = linear (_* a) refl (NP.*-distribʳ-+ a) m

-- Extending the range by terms that vanish: Σ_{j ≤ m + d} f = Σ_{j ≤ m} f.
Σ-extend : ∀ m d (f : ℕ → ℕ) → (∀ i → f (suc (m + i)) ≡ 0) → Σ≤ (m + d) f ≡ Σ≤ m f
Σ-extend m zero f z = cong (λ k → Σ≤ k f) (NP.+-identityʳ m)
Σ-extend m (suc d) f z = trans (cong (λ k → Σ≤ k f) (NP.+-suc m d))
  (trans (cong₂ _+_ (Σ-extend m d f z) (z d)) (NP.+-identityʳ _))
