{-# OPTIONS --safe --without-K #-}
-- `Fourier.TripleCorrelation.triple` on ℤ/2 with the Walsh kernel
-- K(k, x) = (−1)^(kx) over ℤ (L = K, s = 2), for F = id: f = (−1)^F.
module Fourier.TripleCorrelationExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Integer.Base using () renaming (_*_ to _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.FiniteSums ZP.+-*-commutativeRing using (sum)
open import Fourier.Inversion ZP.+-*-commutativeRing using (transform)

xor : Fin 2 → Fin 2 → Fin 2
xor zero y = y
xor (suc zero) zero = suc zero
xor (suc zero) (suc zero) = zero

K : Fin 2 → Fin 2 → ℤ
K (suc zero) (suc zero) = -[1+ 0 ]
K _ _ = + 1

character : ∀ k x y → K k (xor x y) ≡ K k x × K k y
character zero zero zero = refl
character zero zero (suc zero) = refl
character zero (suc zero) zero = refl
character zero (suc zero) (suc zero) = refl
character (suc zero) zero zero = refl
character (suc zero) zero (suc zero) = refl
character (suc zero) (suc zero) zero = refl
character (suc zero) (suc zero) (suc zero) = refl

f : Fin 2 → ℤ
f zero = + 1
f (suc zero) = -[1+ 0 ]

-- Both sides of `triple` (f = g = h): 2·Σ_{x,y} f(x)f(y)f(x ⊕ y) = 8 = Σ_k (T f(k))³; f is a character, so all 4 pairs pass the test.
_ : (+ 2) × sum 2 (λ x → sum 2 (λ y → f x × f y × f (xor x y))) ≡ + 8
_ = refl
_ : sum 2 (λ k → transform K f k × transform K f k × sum 2 (λ z → K z k × f z)) ≡ + 8
_ = refl
