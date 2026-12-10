{-# OPTIONS --safe --without-K #-}
-- Laws p = (1/4, 1/4, 1/2) and q = (1/2, 1/4, 1/4) on {0, 1, 2}; w = p − q
-- = (−1/4, 0, 1/4) has tails H = (0, 1/4, 1/4) ≥ 0. The increasing test
-- f = (1, 2, 5) has increments g = (1, 1, 3), and
-- Σ w·f = −1/4 + 0 + 5/4 = 1 = 1·0 + 1·1/4 + 3·1/4 = Σ g·H ≥ 0.
module Algebra.AbelSummationExample where

open import Data.Integer.Base using (+_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; 1ℚ; _≤_; _*_)
import Data.Rational.Properties as QP
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (True; toWitness)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.RationalOrder using (ordered)
open import Algebra.AbelSummation (CommutativeRing.commutativeSemiring QP.+-*-commutativeRing)
open import Algebra.RangeSum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)

w g : ℕ → ℚ
w 0 = -[1+ 0 ] / 4
w 2 = + 1 / 4
w _ = 0ℚ
g 2 = + 3 / 1
g _ = 1ℚ

expectation : sum 3 (λ x → w x * accumulate g x) ≡ 1ℚ
expectation = refl

tails : sum 3 (λ k → g k * tail 3 w k) ≡ 1ℚ
tails = refl

decided : ∀ {p q} {_ : True (p QP.≤? q)} → p ≤ q
decided {_} {_} {t} = toWitness t

dominance : 0ℚ ≤ sum 3 (λ x → w x * accumulate g x)
dominance = Order.abel-nonneg ordered 3 w g g≥0 H≥0
  where
  g≥0 : ∀ k → 0ℚ ≤ g k
  g≥0 0 = decided
  g≥0 1 = decided
  g≥0 2 = decided
  g≥0 (ℕ.suc (ℕ.suc (ℕ.suc k))) = decided
  H≥0 : ∀ k → 0ℚ ≤ tail 3 w k
  H≥0 0 = decided
  H≥0 1 = decided
  H≥0 2 = decided
  H≥0 (ℕ.suc (ℕ.suc (ℕ.suc k))) rewrite NP.0∸n≡0 k = decided

-- Second order: f(x) = x² = (0, 1, 4) has second differences h = (0, 1, 2);
-- the second tails of w are H₂ = (1/2, 1/2, 1/4), and
-- Σ w·f = 1 = 0·1/2 + 1·1/2 + 2·1/4.
h : ℕ → ℚ
h 0 = 0ℚ
h 1 = 1ℚ
h _ = + 2 / 1

square : sum 3 (λ x → w x * accumulate (accumulate h) x) ≡ 1ℚ
square = refl

second-tails : sum 3 (λ k → h k * tail 3 (tail 3 w) k) ≡ 1ℚ
second-tails = refl
