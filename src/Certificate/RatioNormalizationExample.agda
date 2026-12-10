{-# OPTIONS --safe --without-K #-}
-- Binomial(4, 1/2) masses from the anchor k = 0: r_{k+1}/r_k = (4 − k)/(k + 1),
-- so r = 1, 4, 6, 4, 1. With scale S = 10 the bounds are exact here:
-- L = U = 10, 40, 60, 40, 10, and P(2) = 6/16 lies in [60/160, 60/160].
module Certificate.RatioNormalizationExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _≤_; _*_; _+_; NonNegative; Positive)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.RationalOrder using (ordered)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing QP.+-*-commutativeRing using (semiring)
open import Algebra.Properties.Semiring.Mult semiring using (_×_)

private
  nonneg : ∀ n → NonNegative (n × 1ℚ)
  nonneg zero = _
  nonneg (suc n) = QP.nonNeg+nonNeg⇒nonNeg 1ℚ (n × 1ℚ) {{nonneg n}}

  positive : ∀ q → Positive (suc q × 1ℚ)
  positive q = QP.pos+nonNeg⇒pos 1ℚ (q × 1ℚ) {{nonneg q}}

cancel : ∀ (q : ℕ) x y → x * (suc q × 1ℚ) ≤ y * (suc q × 1ℚ) → x ≤ y
cancel q x y = QP.*-cancelʳ-≤-pos (suc q × 1ℚ) {{positive q}}

open import Certificate.RatioNormalization QP.+-*-commutativeRing ordered cancel

p q : ℕ → ℕ
p k = 4 ℕ.∸ k
q k = k

r : ℕ → ℚ
r 0 = 1ℚ
r 1 = + 4 / 1
r 2 = + 6 / 1
r 3 = + 4 / 1
r 4 = 1ℚ
r _ = 0ℚ

ratio : ∀ k → r (suc k) * ι (suc (q k)) ≡ r k * ι (p k)
ratio 0 = refl
ratio 1 = refl
ratio 2 = refl
ratio 3 = refl
ratio 4 = refl
ratio (suc (suc (suc (suc (suc k))))) = trans (QP.*-zeroˡ (ι (suc (q (5 ℕ.+ k))))) (sym (QP.*-zeroˡ (ι (p (5 ℕ.+ k)))))
  where open import Relation.Binary.PropositionalEquality using (trans; sym)

open Sequence p q r refl ratio 10

bounds : L 2 ≡ 60
bounds = refl

upper-2 : U 2 ≡ 60
upper-2 = refl

-- L₂·Σr ≤ r₂·ΣU over the five masses.
probability : ι (L 2) * (r 0 + (r 1 + (r 2 + (r 3 + (r 4 + 0ℚ))))) ≤ r 2 * (ι (U 0) + (ι (U 1) + (ι (U 2) + (ι (U 3) + (ι (U 4) + 0ℚ)))))
probability = lower 5 nonneg-r 2
  where
  nonneg-r : ∀ k → 0ℚ ≤ r k
  nonneg-r 0 = QP.nonNegative⁻¹ (r 0)
  nonneg-r 1 = QP.nonNegative⁻¹ (r 1)
  nonneg-r 2 = QP.nonNegative⁻¹ (r 2)
  nonneg-r 3 = QP.nonNegative⁻¹ (r 3)
  nonneg-r 4 = QP.nonNegative⁻¹ (r 4)
  nonneg-r (suc (suc (suc (suc (suc k))))) = QP.≤-refl

-- The ratios (4 − k)/(k + 1) are ≥ 1 for k < 2 and ≤ 1 from 2 on, so
-- r_k ≤ r_2 = 6 for every k.
nonneg-r : ∀ k → 0ℚ ≤ r k
nonneg-r 0 = QP.nonNegative⁻¹ (r 0)
nonneg-r 1 = QP.nonNegative⁻¹ (r 1)
nonneg-r 2 = QP.nonNegative⁻¹ (r 2)
nonneg-r 3 = QP.nonNegative⁻¹ (r 3)
nonneg-r 4 = QP.nonNegative⁻¹ (r 4)
nonneg-r (suc (suc (suc (suc (suc k))))) = QP.≤-refl

rising : ∀ k → k ℕ.< 2 → suc (q k) ℕ.≤ p k
rising 0 _ = ℕ.s≤s ℕ.z≤n
rising 1 _ = ℕ.s≤s (ℕ.s≤s ℕ.z≤n)
rising (suc (suc k)) (ℕ.s≤s (ℕ.s≤s ()))

falling : ∀ k → 2 ℕ.≤ k → p k ℕ.≤ suc (q k)
falling 0 ()
falling 1 (ℕ.s≤s ())
falling (suc (suc k)) _ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m∸n≤m 2 k)
  (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n 2) (Data.Nat.Properties.m≤m+n 3 k))
  where import Data.Nat.Properties

module M = Mode p q r nonneg-r ratio 2 rising falling

peak : ∀ k → r k ≤ + 6 / 1
peak = M.mode
