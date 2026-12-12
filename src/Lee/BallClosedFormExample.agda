{-# OPTIONS --safe --without-K #-}
-- V 3 2 = 1 + 2·3·2 + 4·3·1 = 25 points of ℤ³ with |x|₁ ≤ 2.
module Lee.BallClosedFormExample where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Lee.BallVolume using (V)
open import Lee.BallClosedForm using (W)

_ : W 3 2 ≡ 25
_ = refl

_ : V 3 2 ≡ 25
_ = refl
