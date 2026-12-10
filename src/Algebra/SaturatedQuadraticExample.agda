{-# OPTIONS --safe --without-K #-}
-- Over ℚ with c = 1: g₁(1/2) = −1/4 and g₁(2) = 1. Jensen for the points
-- 0 and 2 with equal weights: g₁(1) = 0 ≤ (g₁(0) + g₁(2))/2 = 1/2.
module Algebra.SaturatedQuadraticExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; ½; _/_; _≤_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)
open import Algebra.RationalOrder
open import Algebra.SaturatedQuadratic QP.+-*-commutativeRing ordered square-nonneg total

two : ℚ
two = 1ℚ ℚ.+ 1ℚ

at-half : g 1ℚ ½ ≡ -[1+ 0 ] / 4
at-half = refl

at-two : g 1ℚ two ≡ 1ℚ
at-two = refl

w μ : Fin 2 → ℚ
w _ = ½
μ zero = 0ℚ
μ (suc zero) = two

average : g 1ℚ (sum (λ i → w i ℚ.* μ i)) ≤ sum (λ i → w i ℚ.* g 1ℚ (μ i))
average = jensen 1ℚ (QP.nonNegative⁻¹ 1ℚ) w μ (λ _ → QP.nonNegative⁻¹ ½) refl
  (λ { zero → QP.≤-refl ; (suc zero) → QP.nonNegative⁻¹ two })

open Support zero?
open import Algebra.Definitions.RawMonoid (CommutativeRing.+-rawMonoid QP.+-*-commutativeRing) using (_×_)

-- q = (3, 0, −1) has support 2; with c = 1: 2·2 − 2 = 2 ≤ 10.
q : Fin 3 → ℚ
q zero = 1ℚ ℚ.+ two
q (suc zero) = 0ℚ
q (suc (suc zero)) = ℚ.- 1ℚ

size : support q ≡ 2
size = refl

bound : (1ℚ ℚ.+ 1ℚ) ℚ.* sum q ℚ.- 2 × (1ℚ ℚ.* 1ℚ) ≤ sum (λ i → q i ℚ.* q i)
bound = support-bound 1ℚ q 2 (s≤s (s≤s z≤n))

-- c = 1, p = 2, n = 1/2: 1·2 + g₁(2) − 2·(1/2) = 2 ≤ (3/2)² = 9/4.
termwise : 1ℚ ℚ.* two ℚ.+ g 1ℚ two ℚ.- (1ℚ ℚ.+ 1ℚ) ℚ.* ½ ≤ (two ℚ.- ½) ℚ.* (two ℚ.- ½)
termwise = sq-sub-ge-g 1ℚ {two} {½} (toWitness {a? = 0ℚ QP.≤? ½} _)
  where open import Relation.Nullary.Decidable using (toWitness)

-- k = 1, p = (3, 0, −1) (support 2 ≤ 2), m = 0: 2·2 − 2 − 0 = 2 ≤ 10.
diff-lower : (1ℚ ℚ.+ 1ℚ) ℚ.* sum q ℚ.- 2 × (1ℚ ℚ.* 1ℚ) ℚ.- ((1ℚ ℚ.+ 1ℚ) ℚ.+ (1ℚ ℚ.+ 1ℚ)) ℚ.* sum (λ (_ : Fin 3) → 0ℚ)
  ≤ sum (λ i → (q i ℚ.- 0ℚ) ℚ.* (q i ℚ.- 0ℚ))
diff-lower = sum-sq-diff-lower q (λ _ → 0ℚ) 2 (toWitness {a? = 0ℚ QP.≤? 1ℚ} _) (λ _ → toWitness {a? = 0ℚ QP.≤? 0ℚ} _) (s≤s (s≤s z≤n))
  where open import Relation.Nullary.Decidable using (toWitness)

-- Integer values of k_c: k₂(1) = 3, k₃(2) = 8, k₃(5) = 9.
k₂-one : kc (+ 2 / 1) 1ℚ ≡ + 3 / 1
k₂-one = refl

k₃-two : kc (+ 3 / 1) (+ 2 / 1) ≡ + 8 / 1
k₃-two = refl

k₃-five : kc (+ 3 / 1) (+ 5 / 1) ≡ + 9 / 1
k₃-five = refl
