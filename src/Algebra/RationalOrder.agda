{-# OPTIONS --safe --without-K #-}
-- The rationals as an ordered ring for `Algebra.OrderedSums` and
-- `Algebra.SaturatedQuadratic`: the order of `Probability.Rational`,
-- nonnegative squares (by a sign split), computable totality and a zero
-- test.
module Algebra.RationalOrder where

open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _*_; nonNegative; nonPositive)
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
