{-# OPTIONS --safe --without-K #-}
-- Rounding rational coefficients down to the grid 1/S.
--
-- For a positive integer S put ⌊x⌋_S = ⌊x·S⌋/S (`grid`). For x ≥ 0,
--   0 ≤ ⌊x⌋_S ≤ x  and  x − ⌊x⌋_S ≤ 1/S,
-- from int ⌊p⌋ ≤ p < int ⌊p⌋ + 1 (`Rational.Floor`). Flooring every
-- coefficient is therefore a `Algebra.RoundedConvolution.Rounding` for
-- the prefix length s with loss r = Σ_{j<s} 1/S = s/S (`rounding`), so the
-- multiplication-tree error bound (nℓ + (n − 1)s)/S applies to computed
-- powers of shell-count polynomials over ℚ.
-- Source: certified evaluation of shell-count polynomials for HQC
--   decoding-failure estimates (directed rounding); elementary.
open import Data.Nat.Base as ℕ using (ℕ; suc)
module Rational.FloorRounding (S-1 s : ℕ) where

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Rational.Base as ℚ using (ℚ; mkℚ; 0ℚ; 1ℚ; _*_; _+_; _-_; _≤_; _<_; floor; 1/_; _/_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Data.Empty using (⊥-elim)
open import Rational.Floor using (int; floor-≤; floor->; int-suc; floor-div)
import Relation.Binary.PropositionalEquality
open import Probability.Rational using (ordered)
import Algebra.Bundles
open import Algebra.RangeSum (Algebra.Bundles.CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)
open import Algebra.RoundedConvolution QP.+-*-commutativeRing ordered using (Rounding; Seq; Nonneg)

-- The scale S = S-1 + 1 > 0 and its inverse.
S : ℚ
S = int (+ suc S-1)

u : ℚ
u = 1/ S

private
  Su : S * u ≡ 1ℚ
  Su = QP.*-inverseʳ S

  u-nonneg : 0ℚ ≤ u
  u-nonneg = QP.<⇒≤ (QP.positive⁻¹ u {{QP.1/pos⇒pos S}})

  S-nonneg : 0ℚ ≤ S
  S-nonneg = QP.nonNegative⁻¹ S

  -- The floor of a nonnegative rational is nonnegative.
  floor-nonneg : ∀ p → 0ℚ ≤ p → 0ℚ ≤ int (floor p)
  floor-nonneg p@(mkℚ (+ n) d c) _ = Relation.Binary.PropositionalEquality.subst (λ z → 0ℚ ≤ int z) (sym (floor-div p)) (QP.nonNegative⁻¹ _)
  floor-nonneg p@(mkℚ -[1+ n ] d c) 0≤p = ⊥-elim (ℤ.NonNegative.nonNeg (ℚ.nonNegative 0≤p))

-- ⌊x·S⌋/S.
grid : ℚ → ℚ
grid x = int (floor (x * S)) * u

grid-nonneg : ∀ x → 0ℚ ≤ x → 0ℚ ≤ grid x
grid-nonneg x 0≤x = QP.≤-trans (QP.≤-reflexive (sym (QP.*-zeroˡ u)))
  (QP.*-monoʳ-≤-nonNeg u {{ℚ.nonNegative u-nonneg}} (floor-nonneg (x * S) (QP.≤-trans (QP.≤-reflexive (sym (QP.*-zeroˡ S))) (QP.*-monoʳ-≤-nonNeg S {{ℚ.nonNegative S-nonneg}} 0≤x))))

private
  -- x = (x·S)·u.
  unscale : ∀ x → x ≡ (x * S) * u
  unscale x = sym (trans (QP.*-assoc x S u) (trans (cong (x *_) Su) (QP.*-identityʳ x)))

grid-below : ∀ x → grid x ≤ x
grid-below x = QP.≤-trans (QP.*-monoʳ-≤-nonNeg u {{ℚ.nonNegative u-nonneg}} (floor-≤ (x * S))) (QP.≤-reflexive (sym (unscale x)))

grid-gap : ∀ x → x - grid x ≤ u
grid-gap x = QP.≤-trans (QP.≤-reflexive step₁) (QP.≤-trans (QP.*-monoʳ-≤-nonNeg u {{ℚ.nonNegative u-nonneg}} below-one) (QP.≤-reflexive (QP.*-identityˡ u)))
  where
  f = int (floor (x * S))
  -- x·S − ⌊x·S⌋ ≤ 1.
  below-one : x * S - f ≤ 1ℚ
  below-one = QP.≤-trans (QP.+-monoˡ-≤ (ℚ.- f) (QP.<⇒≤ (floor-> (x * S))))
    (QP.≤-reflexive (trans (cong (_- f) (int-suc (floor (x * S)))) (cancel f)))
    where
    cancel : ∀ a → a + 1ℚ - a ≡ 1ℚ
    cancel = solve-∀
  step₁ : x - grid x ≡ (x * S - f) * u
  step₁ = trans (cong (_- grid x) (unscale x)) (distrib (x * S) f u)
    where
    distrib : ∀ a b c → a * c - b * c ≡ (a - b) * c
    distrib = solve-∀

-- Flooring every coefficient: a rounding with loss Σ_{j<s} 1/S.
rounding : Rounding s (sum s (λ _ → u))
rounding = record
  { ρ = λ x j → grid (x j)
  ; nonneg = λ x nn j → grid-nonneg (x j) (nn j)
  ; below = λ x _ j → grid-below (x j)
  ; loss = λ x _ → mono s (λ j → grid-gap (x j))
  }
  where
  mono : ∀ n {f g : ℕ → ℚ} → (∀ j → f j ≤ g j) → sum n f ≤ sum n g
  mono ℕ.zero _ = QP.≤-refl
  mono (suc n) h = QP.+-mono-≤ (h 0) (mono n (λ j → h (suc j)))
