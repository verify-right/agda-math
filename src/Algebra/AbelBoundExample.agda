{-# OPTIONS --safe --without-K #-}
-- Over ℚ with d = 4: q = (1, −1, 1, −1) and increments δ = (0, 1, 1, 1),
-- so w = (0, 1, 2, 3) and Σ q·w = −2. The tails (0, −1, 0, −1) are ≤ 0,
-- so `tail-bound` gives Σ q·w ≤ 3·0; the prefix sums lie in [0, 1], so
-- `prefix-bound` with B = 1 gives only Σ q·w ≤ 3·2.
module Algebra.AbelBoundExample where

open import Data.Integer.Base using (+_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; z≤n; s≤s)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; 1ℚ; _≤_; _+_; _*_; -_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.RationalOrder using (ordered)
open import Algebra.RangeSum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)
open import Algebra.AbelSummation (CommutativeRing.commutativeSemiring QP.+-*-commutativeRing) using (accumulate; tail)
open import Algebra.AbelBound QP.+-*-commutativeRing ordered

q δ : ℕ → ℚ
q 0 = 1ℚ
q 1 = -[1+ 0 ] / 1
q 2 = 1ℚ
q _ = -[1+ 0 ] / 1
δ 0 = 0ℚ
δ _ = 1ℚ

value : sum 4 (λ x → q x * accumulate δ x) ≡ -[1+ 1 ] / 1
value = refl

private
  δ≥0 : ∀ j → 0ℚ ≤ δ j
  δ≥0 0 = toWitness {a? = 0ℚ QP.≤? 0ℚ} _
  δ≥0 (ℕ.suc _) = toWitness {a? = 0ℚ QP.≤? 1ℚ} _

  tails : ∀ j → j ℕ.< 4 → tail 4 q j ≤ 0ℚ
  tails 0 _ = toWitness {a? = tail 4 q 0 QP.≤? 0ℚ} _
  tails 1 _ = toWitness {a? = tail 4 q 1 QP.≤? 0ℚ} _
  tails 2 _ = toWitness {a? = tail 4 q 2 QP.≤? 0ℚ} _
  tails 3 _ = toWitness {a? = tail 4 q 3 QP.≤? 0ℚ} _
  tails (ℕ.suc (ℕ.suc (ℕ.suc (ℕ.suc _)))) (s≤s (s≤s (s≤s (s≤s ()))))

sharp : sum 4 (λ x → q x * accumulate δ x) ≤ sum 4 δ * 0ℚ
sharp = tail-bound 4 q δ 0ℚ δ≥0 tails

private
  upper : ∀ K → K ℕ.≤ 4 → sum K q ≤ 1ℚ
  upper 0 _ = toWitness {a? = sum 0 q QP.≤? 1ℚ} _
  upper 1 _ = toWitness {a? = sum 1 q QP.≤? 1ℚ} _
  upper 2 _ = toWitness {a? = sum 2 q QP.≤? 1ℚ} _
  upper 3 _ = toWitness {a? = sum 3 q QP.≤? 1ℚ} _
  upper 4 _ = toWitness {a? = sum 4 q QP.≤? 1ℚ} _
  upper (ℕ.suc (ℕ.suc (ℕ.suc (ℕ.suc (ℕ.suc _))))) (s≤s (s≤s (s≤s (s≤s ()))))

  lower : ∀ K → K ℕ.≤ 4 → - 1ℚ ≤ sum K q
  lower 0 _ = toWitness {a? = - 1ℚ QP.≤? sum 0 q} _
  lower 1 _ = toWitness {a? = - 1ℚ QP.≤? sum 1 q} _
  lower 2 _ = toWitness {a? = - 1ℚ QP.≤? sum 2 q} _
  lower 3 _ = toWitness {a? = - 1ℚ QP.≤? sum 3 q} _
  lower 4 _ = toWitness {a? = - 1ℚ QP.≤? sum 4 q} _
  lower (ℕ.suc (ℕ.suc (ℕ.suc (ℕ.suc (ℕ.suc _))))) (s≤s (s≤s (s≤s (s≤s ()))))

coarse : sum 4 (λ x → q x * accumulate δ x) ≤ sum 4 δ * (1ℚ + 1ℚ)
coarse = prefix-bound 4 q δ 1ℚ δ≥0 upper lower
