{-# OPTIONS --safe --without-K #-}
-- Sums of commuting nilpotent elements.
--
-- In a semiring, if xy = yx, x^a = 0 and y^b = 0 with a, b ≥ 1, then
-- (x + y)^(a + b − 1) = 0 (`sum-nilpotent`). By the binomial theorem for
-- commuting elements (standard library,
-- Algebra.Properties.Semiring.Binomial), (x + y)^n is a sum of multiples of
-- x^i y^(n−i). With n = a + b − 1, either i ≥ a or n − i ≥ b, so every term
-- vanishes. The exponent is optimal: in ℤ[s, t]/(s^a, t^b),
-- (s + t)^(a+b−2) has coefficient C(a+b−2, a−1) ≠ 0 at s^(a−1) t^(b−1).
-- Generalizes `Ring.NilpotentSum.sum-nilpotent` (commutative ring,
-- exponent a + b) to commuting elements of a semiring with the sharp
-- exponent.
-- Reference: M. F. Atiyah and I. G. Macdonald, "Introduction to
--   Commutative Algebra", Proposition 1.7 (the nilradical is an ideal).
-- Related: OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/IteratedPeriods/PolarizedTensorAlgebra.lean,
--   `isNilpotent_kroneckerSum` (the Kronecker-sum instance, see
--   `Matrix.KroneckerSum`).
open import Algebra.Bundles using (Semiring)
module Algebra.CommutingNilpotent {c ℓ} (S : Semiring c ℓ) where

open Semiring S
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_)
import Data.Nat.Properties as ℕP
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Algebra.Properties.Semiring.Exp S using (_^_; ^-homo-*)
open import Algebra.Properties.Semiring.Mult S using (_×_; ×-congʳ)
open import Algebra.Properties.Semiring.Sum S using (sum)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum-cong-≋)
import Algebra.Properties.Semiring.Binomial as Binomial
open import Relation.Binary.Reasoning.Setoid setoid
import Relation.Binary.PropositionalEquality as P

private
  times-zero : ∀ n → n × 0# ≈ 0#
  times-zero zero    = refl
  times-zero (suc n) = trans (+-identityˡ _) (times-zero n)

  sum-zero : ∀ n → sum {n} (λ _ → 0#) ≈ 0#
  sum-zero zero    = refl
  sum-zero (suc n) = trans (+-identityˡ _) (sum-zero n)

-- x^i = 0 whenever i ≥ a and x^a = 0.
above : ∀ {x a} i → x ^ a ≈ 0# → a ≤ i → x ^ i ≈ 0#
above {x} {a} i xa a≤i = begin
  x ^ i                  ≡⟨ P.cong (x ^_) (P.sym (ℕP.m+[n∸m]≡n a≤i)) ⟩
  x ^ (a ℕ.+ (i ∸ a))    ≈⟨ ^-homo-* x a (i ∸ a) ⟩
  x ^ a * x ^ (i ∸ a)    ≈⟨ *-cong xa refl ⟩
  0# * x ^ (i ∸ a)       ≈⟨ zeroˡ _ ⟩
  0#                     ∎

-- xy = yx, x^(j+1) = 0, y^(k+1) = 0  ⇒  (x + y)^(j+k+1) = 0.
sum-nilpotent : ∀ {x y j k} → x * y ≈ y * x → x ^ suc j ≈ 0# → y ^ suc k ≈ 0# → (x + y) ^ suc (j ℕ.+ k) ≈ 0#
sum-nilpotent {x} {y} {j} {k} comm xa yb = begin
  (x + y) ^ n             ≈⟨ theorem comm n ⟩
  binomialExpansion n     ≈⟨ sum-cong-≋ term-zero ⟩
  sum {suc n} (λ _ → 0#)  ≈⟨ sum-zero (suc n) ⟩
  0#                      ∎
  where
  open Binomial S x y using (theorem; binomialExpansion; binomialTerm)
  n = suc (j ℕ.+ k)
  term-zero : ∀ (i : Fin (suc n)) → binomialTerm n i ≈ 0#
  term-zero i with suc j ℕP.≤? toℕ i
  ... | yes a≤i = trans (×-congʳ (n C toℕ i) (trans (*-cong (above (toℕ i) xa a≤i) refl) (zeroˡ _))) (times-zero (n C toℕ i))
  ... | no i<a = trans (×-congʳ (n C toℕ i) (trans (*-cong refl (above (n ∸ toℕ i) yb b≤)) (zeroʳ _))) (times-zero (n C toℕ i))
    where
    i≤j : toℕ i ≤ j
    i≤j = ℕP.≤-pred (ℕP.≰⇒> i<a)
    -- n ∸ i = (j ∸ i) + suc k ≥ suc k.
    b≤ : suc k ≤ n ∸ toℕ i
    b≤ = P.subst (suc k ≤_) (P.sym (P.trans (P.cong (_∸ toℕ i) (P.sym (ℕP.+-suc j k))) (ℕP.+-∸-comm (suc k) i≤j)))
           (ℕP.m≤n+m (suc k) (j ∸ toℕ i))
