{-# OPTIONS --safe --without-K #-}
-- Lagrange's identity and the weighted variance identity.
--
-- Over a commutative ring, for vectors a, b, weights w and values c:
--   (Σ aᵢ²)(Σ bⱼ²) − (Σ aᵢbᵢ)² = Σᵢ Σ_{j<i} (aᵢbⱼ − aⱼbᵢ)²       (`lagrange`)
--   (Σ wᵢ)(Σ wᵢcᵢ²) − (Σ wᵢcᵢ)² = Σᵢ Σ_{j<i} wᵢwⱼ(cᵢ − cⱼ)²     (`weighted-variance`)
-- In an ordered ring the right sides are sums of nonnegative terms, which
-- gives the Cauchy–Schwarz inequality (Σab)² ≤ (Σa²)(Σb²) and, with
-- wᵢcᵢ = aᵢ, the weighted form (Σa)² ≤ (Σw)(Σa²/w) for w > 0. Both are
-- exact identities here, so no order or division is needed.
-- Both reduce to `Combinatorics.InvolutionSum.sum-diagonal`: the double
-- sum of a kernel vanishing on the diagonal is the sum over j < i of its
-- symmetrization.
-- Provenance:
--   related result for the weighted Cauchy inequality requested from
--   anthropics/formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b,
--   zeta23/Zeta23/XiPrime/Coeff/Upper.lean (finite Cauchy-type bounds,
--   e.g. `sq_sum_range_le_sum_two_pow_mul_sq`); the identity itself is
--   classical.
-- Reference: G. H. Hardy, J. E. Littlewood, G. Pólya, Inequalities, 2nd
-- ed., Cambridge 1952, §2.4 (Lagrange's identity), §2.8.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.LagrangeIdentity {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum; *-distribʳ-sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CSum
open import Matrix.Ring ring using (sum-neg)
open import Combinatorics.InvolutionSum +-commutativeMonoid using (side; side-cong; sum-diagonal)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)
open import Data.Integer.Base using (+_)

-- Σᵢ Σ_{j<i} g i j.
lower : ∀ {n} → (Fin n → Fin n → Carrier) → Carrier
lower g = sum (λ i → sum (λ j → side j i (g i j) 0# 0#))

private
  sum-zero : ∀ m → sum {m} (λ _ → 0#) ≈ 0#
  sum-zero ℕ.zero = refl
    where import Data.Nat.Base as ℕ
  sum-zero (ℕ.suc m) = trans (+-identityˡ _) (sum-zero m)
    where import Data.Nat.Base as ℕ

-- A kernel vanishing on the diagonal sums to the lower part of its symmetrization.
off-diagonal : ∀ {n} (k s : Fin n → Fin n → Carrier) → (∀ i → k i i ≈ 0#) →
  (∀ i j → k i j + k j i ≈ s i j) → sum (λ i → sum (λ j → k i j)) ≈ lower s
off-diagonal {n} k s diag sym-s = begin
  sum (λ i → sum (λ j → k i j))                                  ≈⟨ sum-diagonal k ⟩
  sum (λ i → k i i) + sum (λ i → sum (λ j → side j i (k i j + k j i) 0# 0#))
     ≈⟨ +-cong (trans (sum-cong-≋ diag) (sum-zero n)) (sum-cong-≋ (λ i → sum-cong-≋ (λ j → side-cong j i (sym-s i j) refl refl))) ⟩
  0# + lower s                                                   ≈⟨ +-identityˡ _ ⟩
  lower s                                                        ∎

-- A product of sums minus a product of sums is a double sum of differences.
product-difference : ∀ {n} (x y u v : Fin n → Carrier) →
  sum x * sum y - sum u * sum v ≈ sum (λ i → sum (λ j → x i * y j - u i * v j))
product-difference {n} x y u v = begin
  sum x * sum y - sum u * sum v
    ≈⟨ +-cong (double x y) (-‿cong (double u v)) ⟩
  sum (λ i → sum (λ j → x i * y j)) - sum (λ i → sum (λ j → u i * v j))
    ≈⟨ difference (λ i → sum (λ j → x i * y j)) (λ i → sum (λ j → u i * v j)) ⟨
  sum (λ i → sum (λ j → x i * y j) - sum (λ j → u i * v j))
    ≈⟨ sum-cong-≋ (λ i → difference (λ j → x i * y j) (λ j → u i * v j)) ⟨
  sum (λ i → sum (λ j → x i * y j - u i * v j)) ∎
  where
  double : ∀ (x y : Fin n → Carrier) → sum x * sum y ≈ sum (λ i → sum (λ j → x i * y j))
  double x y = trans (*-distribʳ-sum (sum y) x) (sum-cong-≋ (λ i → *-distribˡ-sum (x i) y))
  difference : ∀ {m} (f g : Fin m → Carrier) → sum (λ i → f i - g i) ≈ sum f - sum g
  difference f g = trans (CSum.∑-distrib-+ f (λ i → - g i)) (+-congˡ (sum-neg g))

lagrange : ∀ {n} (a b : Fin n → Carrier) →
  sum (λ i → a i * a i) * sum (λ j → b j * b j) - sum (λ i → a i * b i) * sum (λ i → a i * b i)
    ≈ lower (λ i j → (a i * b j - a j * b i) * (a i * b j - a j * b i))
lagrange a b = trans (product-difference (λ i → a i * a i) (λ j → b j * b j) (λ i → a i * b i) (λ i → a i * b i))
  (off-diagonal (λ i j → a i * a i * (b j * b j) - a i * b i * (a j * b j)) (λ i j → (a i * b j - a j * b i) * (a i * b j - a j * b i)) (λ i → solve 2 (λ x y → x :* x :* (y :* y) :- x :* y :* (x :* y) := con (+ 0)) refl (a i) (b i))
    (λ i j → solve 4 (λ ai bi aj bj → (ai :* ai :* (bj :* bj) :- ai :* bi :* (aj :* bj)) :+ (aj :* aj :* (bi :* bi) :- aj :* bj :* (ai :* bi))
                                     := (ai :* bj :- aj :* bi) :* (ai :* bj :- aj :* bi)) refl (a i) (b i) (a j) (b j)))

weighted-variance : ∀ {n} (w x : Fin n → Carrier) →
  sum w * sum (λ j → w j * (x j * x j)) - sum (λ i → w i * x i) * sum (λ i → w i * x i)
    ≈ lower (λ i j → w i * w j * ((x i - x j) * (x i - x j)))
weighted-variance w x = trans (product-difference w (λ j → w j * (x j * x j)) (λ i → w i * x i) (λ i → w i * x i))
  (off-diagonal (λ i j → w i * (w j * (x j * x j)) - w i * x i * (w j * x j)) (λ i j → w i * w j * ((x i - x j) * (x i - x j))) (λ i → solve 2 (λ w x → w :* (w :* (x :* x)) :- w :* x :* (w :* x) := con (+ 0)) refl (w i) (x i))
    (λ i j → solve 4 (λ wi xi wj xj → (wi :* (wj :* (xj :* xj)) :- wi :* xi :* (wj :* xj)) :+ (wj :* (wi :* (xi :* xi)) :- wj :* xj :* (wi :* xi))
                                     := wi :* wj :* ((xi :- xj) :* (xi :- xj))) refl (w i) (x i) (w j) (x j)))

-- (Σ wa²)(Σ wb²) − (Σ wab)² = Σᵢ Σ_{j<i} wᵢwⱼ(aᵢbⱼ − aⱼbᵢ)².
weighted-lagrange : ∀ {n} (w a b : Fin n → Carrier) →
  sum (λ i → w i * (a i * a i)) * sum (λ j → w j * (b j * b j)) - sum (λ i → w i * (a i * b i)) * sum (λ i → w i * (a i * b i))
    ≈ lower (λ i j → w i * w j * ((a i * b j - a j * b i) * (a i * b j - a j * b i)))
weighted-lagrange w a b = trans (product-difference (λ i → w i * (a i * a i)) (λ j → w j * (b j * b j)) (λ i → w i * (a i * b i)) (λ i → w i * (a i * b i)))
  (off-diagonal (λ i j → w i * (a i * a i) * (w j * (b j * b j)) - w i * (a i * b i) * (w j * (a j * b j)))
    (λ i j → w i * w j * ((a i * b j - a j * b i) * (a i * b j - a j * b i)))
    (λ i → solve 3 (λ w x y → w :* (x :* x) :* (w :* (y :* y)) :- w :* (x :* y) :* (w :* (x :* y)) := con (+ 0)) refl (w i) (a i) (b i))
    (λ i j → solve 6 (λ wi ai bi wj aj bj → (wi :* (ai :* ai) :* (wj :* (bj :* bj)) :- wi :* (ai :* bi) :* (wj :* (aj :* bj)))
                                          :+ (wj :* (aj :* aj) :* (wi :* (bi :* bi)) :- wj :* (aj :* bj) :* (wi :* (ai :* bi)))
                                          := wi :* wj :* ((ai :* bj :- aj :* bi) :* (ai :* bj :- aj :* bi))) refl (w i) (a i) (b i) (w j) (a j) (b j)))
