{-# OPTIONS --safe --without-K #-}

-- 13 divides 5² + 1 = 26, and gcd(13, 5 + i) = 2 + 3i gives 13 = 2² + 3².
module NumberTheory.TwoSquaresExample where

open import Data.Integer.Base using (+_)
open import Data.Nat.Primality using (prime?)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.TwoSquares using (two-squares)

thirteen = two-squares 13 (toWitness {a? = prime? 13} _) (+ 5) (+ 2) refl

a-value : proj₁ thirteen ≡ + 2
a-value = refl

b-value : proj₁ (proj₂ thirteen) ≡ + 3
b-value = refl
