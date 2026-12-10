{-# OPTIONS --safe --without-K #-}
-- Abel bounds for sums with monotone nonnegative weights.
--
-- Give the weights by nonnegative increments δ, so w = accumulate δ
-- (w(x) = Σ_{j≤x} δ(j)) is nonnegative and nondecreasing by construction.
-- By `Algebra.AbelSummation.abel`, Σ_{x<d} q(x)w(x) = Σ_{j<d} δ(j)·T(j)
-- with tails T(j) = Σ_{j≤x<d} q(x). Hence
--   * if every tail T(j), j < d, is at most t, then
--     Σ q·w ≤ (Σ_{j<d} δ(j))·t = w(d − 1)·t      (`tail-bound`);
--   * in an ordered commutative ring, if every prefix sum
--     Q(K) = Σ_{k<K} q(k), K ≤ d, satisfies −B ≤ Q(K) ≤ B, then
--     T(j) = Q(d) − Q(j) ≤ 2B and Σ q·w ≤ w(d − 1)·2B     (`prefix-bound`).
-- Applying `prefix-bound` to −q gives the lower bound −w(d − 1)·2B.
-- Provenance: anthropics/formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b,
--   zeta23/Zeta23/XiPrime/Transfer/Dependence.lean,
--   `norm_sum_smul_le_of_monotone` (‖Σ w_k q_k‖ ≤ 2WB for monotone
--   0 ≤ w ≤ W and prefix sums of norm ≤ B). Constructive counterpart for
--   scalars in an ordered ring, one side at a time; `tail-bound` needs only
--   the tails, not the prefix sums.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Algebra.AbelBound {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′) where

open CommutativeRing R
open Ordered O
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _<_; z≤n; s≤s) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties using (m+[n∸m]≡n)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.RangeSum semiring using (sum; sum-cong; sum-scaleʳ; sum-split)
open import Algebra.AbelSummation commutativeSemiring using (accumulate; tail; abel)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:-_)

private
  sum-mono : ∀ n {f g} → (∀ j → j < n → f j ≤ g j) → sum n f ≤ sum n g
  sum-mono zero h = ≤-reflexive refl
  sum-mono (suc n) h = +-mono (h 0 (s≤s z≤n)) (sum-mono n (λ j j<n → h (suc j) (s≤s j<n)))

tail-bound : ∀ d (q δ : ℕ → Carrier) t → (∀ j → 0# ≤ δ j) → (∀ j → j < d → tail d q j ≤ t) →
  sum d (λ x → q x * accumulate δ x) ≤ sum d δ * t
tail-bound d q δ t δ≥0 T≤t = ≤-trans (≤-reflexive (abel d q δ))
  (≤-trans (sum-mono d (λ j j<d → *-mono-nonneg (δ≥0 j) (T≤t j j<d)))
    (≤-reflexive (sum-scaleʳ d t δ)))

-- T(j) = Q(d) − Q(j) for j ≤ d.
tail-difference : ∀ d (q : ℕ → Carrier) {j} → j ≤ℕ d → tail d q j ≈ sum d q - sum j q
tail-difference d q {j} j≤d = begin
  tail d q j
    ≈⟨ solve 2 (λ a t → t := (a :+ t) :- a) refl (sum j q) (tail d q j) ⟩
  (sum j q + tail d q j) - sum j q
    ≈⟨ +-congʳ (sym (sum-split j (d ∸ j) q)) ⟩
  sum (j ℕ.+ (d ∸ j)) q - sum j q
    ≡⟨ P.cong (λ n → sum n q - sum j q) (m+[n∸m]≡n j≤d) ⟩
  sum d q - sum j q ∎

prefix-bound : ∀ d (q δ : ℕ → Carrier) B → (∀ j → 0# ≤ δ j) →
  (∀ K → K ≤ℕ d → sum K q ≤ B) → (∀ K → K ≤ℕ d → - B ≤ sum K q) →
  sum d (λ x → q x * accumulate δ x) ≤ sum d δ * (B + B)
prefix-bound d q δ B δ≥0 Q≤B -B≤Q = tail-bound d q δ (B + B) δ≥0 (λ j j<d →
  ≤-trans (≤-reflexive (tail-difference d q (<⇒≤ j<d)))
    (+-mono (Q≤B d ≤-refl′) (neg-le (-B≤Q j (<⇒≤ j<d)))))
  where
  open import Data.Nat.Properties using (<⇒≤) renaming (≤-refl to ≤-refl′)
  -- −B ≤ x implies −x ≤ B.
  neg-le : ∀ {x} → - B ≤ x → - x ≤ B
  neg-le {x} h = ≤-trans (≤-reflexive (solve 2 (λ b x → :- x := :- b :+ (b :- x)) refl B x))
    (≤-trans (+-mono h (≤-reflexive refl)) (≤-reflexive (solve 2 (λ b x → x :+ (b :- x) := b) refl B x)))
    where open import Ring.IntegerSolver R using (:-_)
