{-# OPTIONS --safe --without-K #-}
-- The floor of a rational: ⌊p⌋ ≤ p < ⌊p⌋ + 1 (`floor-below`, `floor-above`),
-- for stdlib's `Data.Rational.Base.floor` (numerator divided by denominator).
-- Proof: for p = n/d with d > 0, integer division gives ⌊n/d⌋·d ≤ n < (⌊n/d⌋ + 1)·d
-- (`Data.Integer.DivMod`: `[n/d]*d≤n`, `n<s[n/ℕd]*d`); compare in ℚᵘ.
-- Related: Mathlib `Int.floor_le`, `Int.lt_floor_add_one`.
module Rational.Floor where

open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Integer.DivMod using ([n/d]*d≤n; n<s[n/ℕd]*d; div-pos-is-/ℕ)
open import Data.Rational.Base as ℚ using (ℚ; _≤_; _<_; floor; ↥_; ↧_; ↧ₙ_; toℚᵘ)
import Data.Rational.Properties as QP
import Data.Rational.Unnormalised.Base as U
import Data.Rational.Unnormalised.Properties as UP
open import Relation.Binary.PropositionalEquality as P using (_≡_; subst; cong; sym)
open import Algebra.IntegerRational using (ι)

private
  ι≃ : ∀ z → toℚᵘ (ι z) U.≃ U.mkℚᵘ z 0
  ι≃ z = QP.toℚᵘ-fromℚᵘ (U.mkℚᵘ z 0)

floor-below : ∀ p → ι (floor p) ≤ p
floor-below p@record{} = QP.toℚᵘ-cancel-≤ (UP.≤-respˡ-≃ (UP.≃-sym (ι≃ (floor p)))
  (U.*≤* (subst (floor p ℤ.* ↧ p ℤ.≤_) (sym (ℤP.*-identityʳ (↥ p))) ([n/d]*d≤n (↥ p) (↧ p)))))

floor-above : ∀ p → p < ι (floor p ℤ.+ + 1)
floor-above p@record{} = QP.toℚᵘ-cancel-< (UP.<-respʳ-≃ (UP.≃-sym (ι≃ (floor p ℤ.+ + 1))) (U.*<* key))
  where
  eq : ℤ.suc (↥ p ℤ./ℕ ↧ₙ p) ℤ.* ↧ p ≡ (floor p ℤ.+ + 1) ℤ.* ↧ p
  eq = cong (ℤ._* ↧ p) (P.trans (cong ℤ.suc (sym (div-pos-is-/ℕ (↥ p) (↧ₙ p)))) (ℤP.+-comm (+ 1) (floor p)))
  key : ↥ p ℤ.* + 1 ℤ.< (floor p ℤ.+ + 1) ℤ.* ↧ p
  key = P.subst₂ ℤ._<_ (sym (ℤP.*-identityʳ (↥ p))) eq (n<s[n/ℕd]*d (↥ p) (↧ₙ p))
