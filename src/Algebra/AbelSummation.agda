{-# OPTIONS --safe --without-K #-}
-- Abel summation with tail sums.
--
-- Write a test function as accumulated increments, f(x) = Σ_{k≤x} g(k)
-- (`accumulate`), and let H(k) = Σ_{k≤x<N} w(x) be the tail sums of a
-- weight w. Then
--   Σ_{x<N} w(x)·f(x) = Σ_{k<N} g(k)·H(k)          (`abel`).
-- Consequently, in an ordered commutative semiring, nonnegative
-- increments (f increasing from f(0) = g(0) ≥ 0) and nonnegative tails
-- give Σ w·f ≥ 0 (`abel-nonneg`). With w = p − q for two laws p, q on
-- {0, …, N − 1}, H(k) ≥ 0 is first-order stochastic dominance of p over
-- q, and the conclusion is E_p f ≥ E_q f for every nonnegative increasing
-- f. Only the tails of p − q enter, not its marginal bounds.
-- Provenance: the one-dimensional case of the iterated Abel summation in
--   anthropics/formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b,
--   zeta23 (H(k) = Σ_{x ≥ k}(p − q)(x), f = Σ_{k≤x} g(k)), derived
--   extension. The prefix-sum form is Mathlib
--   35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/Algebra/BigOperators/Module.lean, `Finset.sum_range_by_parts`.
open import Algebra.Bundles using (CommutativeSemiring)
import Probability.Order
module Algebra.AbelSummation {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.RangeSum semiring using (sum; sum-cong; sum-+; sum-scaleˡ)

-- f(x) = Σ_{k≤x} g(k).
accumulate : (ℕ → Carrier) → ℕ → Carrier
accumulate g x = sum (suc x) g

-- H(k) = Σ_{k≤x<N} w(x).
tail : ℕ → (ℕ → Carrier) → ℕ → Carrier
tail N w k = sum (N ∸ k) (λ x → w (k ℕ.+ x))

abel : ∀ N (w g : ℕ → Carrier) →
  sum N (λ x → w x * accumulate g x) ≈ sum N (λ k → g k * tail N w k)
abel zero w g = refl
abel (suc N) w g = begin
  w 0 * (g 0 + 0#) + sum N (λ x → w (suc x) * (g 0 + accumulate (λ k → g (suc k)) x))
    ≈⟨ +-congʳ (*-congˡ (+-identityʳ (g 0))) ⟩
  w 0 * g 0 + sum N (λ x → w (suc x) * (g 0 + accumulate (λ k → g (suc k)) x))
    ≈⟨ +-congˡ (trans (sum-cong N (λ x → distribˡ (w (suc x)) _ _)) (sum-+ N _ _)) ⟩
  w 0 * g 0 + (sum N (λ x → w (suc x) * g 0) + sum N (λ x → w (suc x) * accumulate (λ k → g (suc k)) x))
    ≈⟨ sym (+-assoc _ _ _) ⟩
  w 0 * g 0 + sum N (λ x → w (suc x) * g 0) + sum N (λ x → w (suc x) * accumulate (λ k → g (suc k)) x)
    ≈⟨ +-cong first (abel N (λ x → w (suc x)) (λ k → g (suc k))) ⟩
  g 0 * sum (suc N) w + sum N (λ k → g (suc k) * tail N (λ x → w (suc x)) k)
    ≡⟨⟩
  sum (suc N) (λ k → g k * tail (suc N) w k) ∎
  where
  first : w 0 * g 0 + sum N (λ x → w (suc x) * g 0) ≈ g 0 * sum (suc N) w
  first = trans (+-cong (*-comm _ _) (trans (sum-cong N (λ x → *-comm _ _)) (sum-scaleˡ N (g 0) _)))
    (sym (distribˡ (g 0) _ _))

module Order {ℓ′} (O : Probability.Order.Ordered R ℓ′) where
  open Probability.Order.Ordered O
  open import Probability.Order R using (module Properties)
  open Properties O using (sum-mono)

  private
    sum-nonneg : ∀ n f → (∀ j → 0# ≤ f j) → 0# ≤ sum n f
    sum-nonneg zero f h = ≤-reflexive refl
    sum-nonneg (suc n) f h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h 0) (sum-nonneg n (λ j → f (suc j)) (λ j → h (suc j))))

  abel-nonneg : ∀ N (w g : ℕ → Carrier) → (∀ k → 0# ≤ g k) → (∀ k → 0# ≤ tail N w k) →
    0# ≤ sum N (λ x → w x * accumulate g x)
  abel-nonneg N w g g≥0 H≥0 = ≤-trans
    (sum-nonneg N _ (λ k → ≤-trans (≤-reflexive (sym (zeroʳ (g k)))) (*-mono-nonneg (g≥0 k) (H≥0 k))))
    (≤-reflexive (sym (abel N w g)))
