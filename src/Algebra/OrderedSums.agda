{-# OPTIONS --safe --without-K #-}
-- Finite inequalities in ordered commutative rings.
--
-- The order is the interface `Probability.Order.Ordered` (preorder
-- compatible with + and with multiplication by nonnegative elements)
-- together with nonnegativity of squares; ℤ and ℚ are instances.
-- Results:
--   * Cauchy–Schwarz (Σaᵢbᵢ)² ≤ (Σaᵢ²)(Σbᵢ²) and the weighted form
--     (Σwᵢcᵢ)² ≤ (Σwᵢ)(Σwᵢcᵢ²) for w ≥ 0 (`cauchy-schwarz`,
--     `weighted-cauchy`), and (Σwab)² ≤ (Σwa²)(Σwb²) (`weighted-cauchy-schwarz`), from the exact identities of
--     `Algebra.LagrangeIdentity`;
--   * (Σ_{i<n} aᵢ)² ≤ Σ_{i<n} 2^(i+1) aᵢ² (`sq-sum-le`);
--   * for 0 ≤ x and 2x ≤ 1, Σ_{r<R} x^(r+1) ≤ 2x (`geometric-partial`).
-- Provenance:
--   anthropics/formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b,
--   zeta23/Zeta23/XiPrime/Coeff/Upper.lean,
--   `sq_sum_range_le_sum_two_pow_mul_sq` (direct port to ordered rings);
--   zeta23/Zeta23/XiPrime/Transfer/Dependence.lean, `geom_partial_le`
--   (constructive counterpart: finite induction instead of comparison with
--   the infinite series; x ≤ 1/2 stated as 2x ≤ 1).
open import Algebra.Bundles using (CommutativeRing)
open import Level using (Level)
open import Probability.Order using (Ordered)
module Algebra.OrderedSums {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (square-nonneg : let open CommutativeRing R in ∀ x → Ordered._≤_ O 0# (x * x)) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Nat.Base using (ℕ) renaming (zero to 0ℕ; suc to 1+)
open import Algebra.Properties.Semiring.Sum semiring using (sum)
open import Algebra.Definitions.RawSemiring (Algebra.Bundles.Semiring.rawSemiring semiring) using (_^_)
import Algebra.Bundles
open import Algebra.LagrangeIdentity R using (lower; lagrange; weighted-variance; weighted-lagrange)
open import Combinatorics.InvolutionSum +-commutativeMonoid using (side)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)
open import Data.Integer.Base using (+_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Fin.Properties using (<-cmp)

private
  -- x ≤ y follows from 0 ≤ y − x.
  from-difference : ∀ {x y} → 0# ≤ y - x → x ≤ y
  from-difference {x} {y} h = ≤-trans (≤-reflexive (sym (+-identityˡ x)))
    (≤-trans (+-mono h ≤-refl) (≤-reflexive (solve 2 (λ x y → (y :- x) :+ x := y) refl x y)))

  sum-nonneg : ∀ {n} {f : Fin n → Carrier} → (∀ i → 0# ≤ f i) → 0# ≤ sum f
  sum-nonneg {0ℕ} h = ≤-refl
  sum-nonneg {1+ n} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono (h zero) (sum-nonneg (λ i → h (suc i))))

  side-nonneg : ∀ {n} (i j : Fin n) {x} → 0# ≤ x → 0# ≤ side j i x 0# 0#
  side-nonneg i j h with <-cmp j i
  ... | tri< _ _ _ = h
  ... | tri≈ _ _ _ = ≤-refl
  ... | tri> _ _ _ = ≤-refl

  lower-nonneg : ∀ {n} {g : Fin n → Fin n → Carrier} → (∀ i j → 0# ≤ g i j) → 0# ≤ lower g
  lower-nonneg h = sum-nonneg (λ i → sum-nonneg (λ j → side-nonneg i j (h i j)))

  mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
  mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

cauchy-schwarz : ∀ {n} (a b : Fin n → Carrier) →
  sum (λ i → a i * b i) * sum (λ i → a i * b i) ≤ sum (λ i → a i * a i) * sum (λ j → b j * b j)
cauchy-schwarz {n} a b = from-difference (≤-trans (lower-nonneg {n} (λ i j → square-nonneg (a i * b j - a j * b i))) (≤-reflexive (sym (lagrange a b))))

weighted-cauchy : ∀ {n} (w x : Fin n → Carrier) → (∀ i → 0# ≤ w i) →
  sum (λ i → w i * x i) * sum (λ i → w i * x i) ≤ sum w * sum (λ j → w j * (x j * x j))
weighted-cauchy {n} w x nn = from-difference (≤-trans
  (lower-nonneg {n} (λ i j → mul-nonneg (mul-nonneg (nn i) (nn j)) (square-nonneg (x i - x j))))
  (≤-reflexive (sym (weighted-variance w x))))

-- (Σ wab)² ≤ (Σ wa²)(Σ wb²) for w ≥ 0.
weighted-cauchy-schwarz : ∀ {n} (w a b : Fin n → Carrier) → (∀ i → 0# ≤ w i) →
  sum (λ i → w i * (a i * b i)) * sum (λ i → w i * (a i * b i)) ≤ sum (λ i → w i * (a i * a i)) * sum (λ j → w j * (b j * b j))
weighted-cauchy-schwarz {n} w a b nn = from-difference (≤-trans
  (lower-nonneg {n} (λ i j → mul-nonneg (mul-nonneg (nn i) (nn j)) (square-nonneg (a i * b j - a j * b i))))
  (≤-reflexive (sym (weighted-lagrange w a b))))

------------------------------------------------------------------------
-- (Σ aᵢ)² ≤ Σ 2^(i+1) aᵢ²

two : Carrier
two = 1# + 1#

private
  -- (x + y)² ≤ 2x² + 2y², since the difference is (x − y)².
  sq-add-le : ∀ x y → (x + y) * (x + y) ≤ two * (x * x) + two * (y * y)
  sq-add-le x y = from-difference (≤-trans (square-nonneg (x - y)) (≤-reflexive
    (solve 2 (λ x y → (x :- y) :* (x :- y) := (two′ :* (x :* x) :+ two′ :* (y :* y)) :- (x :+ y) :* (x :+ y)) refl x y)))
    where two′ = con (+ 1) :+ con (+ 1)

  two-nonneg : 0# ≤ two
  two-nonneg = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono 0≤1 0≤1)

sq-sum-le : ∀ {n} (a : Fin n → Carrier) →
  sum a * sum a ≤ sum (λ i → two ^ (1+ (toℕ i)) * (a i * a i))
sq-sum-le {0ℕ} a = ≤-reflexive (zeroˡ 0#)
sq-sum-le {1+ n} a = ≤-trans (sq-add-le (a zero) S)
  (≤-trans (+-mono (≤-reflexive (*-congʳ (sym (*-identityʳ two))))
                   (*-mono-nonneg two-nonneg (sq-sum-le (λ i → a (suc i)))))
           (≤-reflexive (+-congˡ (trans (*-distribˡ-sum′ {n} two T) (sum-cong {n} (λ i → sym (*-assoc two (two ^ (1+ (toℕ i))) (a (suc i) * a (suc i)))))))))
  where
  S = sum (λ i → a (suc i))
  T : Fin n → Carrier
  T i = two ^ (1+ (toℕ i)) * (a (suc i) * a (suc i))
  open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; sum-cong-≋)
  *-distribˡ-sum′ = *-distribˡ-sum
  sum-cong = sum-cong-≋

------------------------------------------------------------------------
-- Geometric partial sums

geometric-partial : ∀ R {x} → 0# ≤ x → two * x ≤ 1# → sum {R} (λ r → x ^ (1+ (toℕ r))) ≤ two * x
geometric-partial 0ℕ {x} x≥0 _ = mul-nonneg two-nonneg x≥0
geometric-partial (1+ R) {x} x≥0 small = ≤-trans
  (≤-reflexive (+-congˡ (sym (*-distribˡ-sum {R} x (λ r → x ^ (1+ (toℕ r)))))))
  (≤-trans (+-mono ≤-refl (*-mono-nonneg x≥0 (≤-trans (geometric-partial R x≥0 small) small)))
           (≤-reflexive (solve 1 (λ x → x :* con (+ 1) :+ x :* con (+ 1) := (con (+ 1) :+ con (+ 1)) :* x) refl x)))
  where open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
