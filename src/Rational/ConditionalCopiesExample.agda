{-# OPTIONS --safe --without-K #-}
-- History 0 has row (1/4, 1/4), history 1 has mass 0 and row (0, 0).
-- Given h = 0 the two copies are independent fair bits: C(0, 1, 0) = 1/8
-- (`pair`); the zero row stays zero (`empty`); the marginal is J (`back`).
module Rational.ConditionalCopiesExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _≤_)
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Properties.CommutativeMonoid.Sum QP.+-0-commutativeMonoid using (sum)
open import Rational.ConditionalCopies

J : Fin 2 → Fin 2 → ℚ
J _ 0F = + 1 / 4
J _ 1F = 0ℚ

nonneg : ∀ x h → 0ℚ ≤ J x h
nonneg _ 0F = QP.nonNegative⁻¹ _
nonneg _ 1F = QP.≤-refl

pair : copies J nonneg 0F 1F 0F ≡ + 1 / 8
pair = refl

empty : copies J nonneg 0F 1F 1F ≡ 0ℚ
empty = refl

back : sum (λ x′ → copies J nonneg 0F x′ 0F) ≡ + 1 / 4
back = refl
