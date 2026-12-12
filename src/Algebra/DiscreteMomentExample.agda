{-# OPTIONS --safe --without-K #-}
-- Profiles f = (0, 1, 1, 3) ≤ g = (1, 2, 2, 3) on the window {0, …, 3}:
-- deg f = 3·3 − (0 + 1 + 1) = 7 and deg g = 9 − 5 = 4. `degree-compare`
-- gives deg g ≤ deg f, and its equality case shows deg g ≠ deg f because
-- f(0) ≠ g(0).
module Algebra.DiscreteMomentExample where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Integer.Base using (ℤ; +_; +≤+)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.DiscreteMoment

f g : ℕ → ℤ
f 0 = + 0
f 1 = + 1
f 2 = + 1
f _ = + 3
g 0 = + 1
g 1 = + 2
g 2 = + 2
g _ = + 3

degrees : degree 3 f ≡ + 7
degrees = refl

degrees′ : degree 3 g ≡ + 4
degrees′ = refl

below : ∀ i → i Data.Nat.Base.< 3 → Data.Integer.Base._≤_ (f i) (g i)
below 0 _ = +≤+ z≤n
below 1 _ = +≤+ (s≤s z≤n)
below 2 _ = +≤+ (s≤s z≤n)
below (suc (suc (suc _))) (s≤s (s≤s (s≤s ())))

strict : degree 3 g ≡ degree 3 f → ⊥
strict e with equal→ (degree-compare 3 f g below refl) e 0 (s≤s z≤n)
... | ()
