{-# OPTIONS --safe --without-K #-}
-- The rationals as an ordered ring for `Algebra.OrderedSums` and
-- `Algebra.SaturatedQuadratic`: the order of `Probability.Rational`,
-- nonnegative squares (by a sign split), computable totality and a zero
-- test.
module Algebra.RationalOrder where

open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _*_; nonNegative; nonPositive; positive)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Empty using (⊥-elim)
import Data.Rational.Properties as QP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary.Decidable.Core using (Dec)
open import Probability.Rational public using (ordered)

square-nonneg : ∀ p → 0ℚ ≤ p * p
square-nonneg p with QP.≤-total 0ℚ p
... | inj₁ 0≤p = QP.nonNegative⁻¹ (p * p) {{QP.nonNeg*nonNeg⇒nonNeg p {{nonNegative 0≤p}} p {{nonNegative 0≤p}}}}
... | inj₂ p≤0 = QP.nonNegative⁻¹ (p * p) {{QP.nonPos*nonPos⇒nonNeg p {{nonPositive p≤0}} p {{nonPositive p≤0}}}}

total : ∀ p q → p ≤ q ⊎ q ≤ p
total = QP.≤-total

zero? : ∀ p → Dec (p ≡ 0ℚ)
zero? p = p QP.≟ 0ℚ

-- Cancelling a nonnegative factor: a = 0 or x ≤ y (for `Algebra.ChiSquareKernel`).
cancel : ∀ a x y → 0ℚ ≤ a → a * x ≤ a * y → a ≡ 0ℚ ⊎ x ≤ y
cancel a x y 0≤a le with QP.<-cmp 0ℚ a
... | tri< 0<a _ _ = inj₂ (QP.*-cancelˡ-≤-pos a {{positive 0<a}} le)
... | tri≈ _ e _ = inj₁ (Relation.Binary.PropositionalEquality.sym e)
  where import Relation.Binary.PropositionalEquality
... | tri> _ _ a<0 = ⊥-elim (QP.<-irrefl Relation.Binary.PropositionalEquality.refl (QP.<-≤-trans a<0 0≤a))
  where import Relation.Binary.PropositionalEquality
