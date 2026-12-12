{-# OPTIONS --safe --without-K #-}

-- 7 divides 2² + 2 + 1 = 7; gcd(7, 2 − ω) = 2 − ω, and 4 + 2 + 1 = 7.
module NumberTheory.EisensteinPrimesExample where

open import Data.Integer.Base using (+_; -_)
open import Data.Nat.Primality using (prime?)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.EisensteinPrimes using (eisenstein-form)

seven = eisenstein-form 7 (toWitness {a? = prime? 7} _) (+ 2) (+ 1) refl

a-value : proj₁ seven ≡ + 2
a-value = refl

b-value : proj₁ (proj₂ seven) ≡ - + 1
b-value = refl
