{-# OPTIONS --safe --without-K #-}
-- f = g = (1/2, 1/2) rounded down to F = G = (1/4, 1/2). Over the first two
-- degrees the prefix error of the product is at most ‖f − F‖ + ‖g − G‖ = 1/2.
module Algebra.TruncatedConvolutionExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _/_; _≤_; _-_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (from-yes)
open import Algebra.RationalOrder using (ordered)
open import Algebra.TruncatedConvolution QP.+-*-commutativeRing ordered
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing QP.+-*-commutativeRing using (semiring)
open import Algebra.RangeSum semiring using (sum)

f F : ℕ → ℚ
f zero = ½
f (suc zero) = ½
f _ = 0ℚ
F zero = + 1 / 4
F (suc zero) = ½
F _ = 0ℚ

d-nonneg : ∀ j → 0ℚ ≤ f j - F j
d-nonneg zero = from-yes (0ℚ QP.≤? (½ - + 1 / 4))
d-nonneg (suc zero) = from-yes (0ℚ QP.≤? (½ - ½))
d-nonneg (suc (suc j)) = from-yes (0ℚ QP.≤? (0ℚ - 0ℚ))

F-nonneg : ∀ j → 0ℚ ≤ F j
F-nonneg zero = from-yes (0ℚ QP.≤? + 1 / 4)
F-nonneg (suc zero) = from-yes (0ℚ QP.≤? ½)
F-nonneg (suc (suc j)) = QP.≤-refl

f-nonneg : ∀ j → 0ℚ ≤ f j
f-nonneg zero = from-yes (0ℚ QP.≤? ½)
f-nonneg (suc zero) = from-yes (0ℚ QP.≤? ½)
f-nonneg (suc (suc j)) = QP.≤-refl

bound : _ ≤ _
bound = error-bound 2 f F f F d-nonneg F-nonneg d-nonneg f-nonneg (from-yes (sum 2 f QP.≤? 1ℚ)) (from-yes (sum 2 F QP.≤? 1ℚ))

total-error : sum 2 (λ a → f a - F a) Data.Rational.Base.+ sum 2 (λ b → f b - F b) ≡ ½
total-error = refl
