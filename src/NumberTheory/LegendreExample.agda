{-# OPTIONS --safe --without-K #-}
-- p = 2, n = 10 = 1010₂: ⌊10/2⌋ + ⌊10/4⌋ + ⌊10/8⌋ = 5 + 2 + 1 = 8, the
-- binary digit sum is 2, and (2 − 1)·8 + 2 = 10; 2⁸ divides 10!.
-- For p = 3: L(10) = 3 + 1 = 4, 10 = 101₃ has digit sum 2, and
-- 2·4 + 2 = 10.
module NumberTheory.LegendreExample where

open import Data.Nat.Base using (ℕ; _!; _^_; _≤_; _*_; s≤s; z≤n)
open import Data.Nat.Divisibility using (_∣_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import NumberTheory.Legendre as Legendre

module Two = Legendre 0
module Three = Legendre 1

two-L : Two.legendre 10 ≡ 8
two-L = refl

two-sum : Two.T 10 10 ≡ 8
two-sum = refl

two-digits : Two.digit-sum 10 ≡ 2
two-digits = refl

two-divides : 2 ^ 8 ∣ 10 !
two-divides = Two.legendre-divides 10

three-L : Three.legendre 10 ≡ 4
three-L = refl

three-digits : Three.digit-sum 10 ≡ 2
three-digits = refl

-- 10 < 2⁴, so the binary digit sum is at most 4.
two-bound : Two.digit-sum 10 ≤ 4 * 1
two-bound = Two.digit-sum-bound 4 10 (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
