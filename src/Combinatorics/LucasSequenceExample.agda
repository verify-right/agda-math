{-# OPTIONS --safe --without-K #-}

-- Fibonacci numbers (a = b = 1 over ℤ): F₁₀ = 55, and the doubling
-- formula F₁₁ = F₆² + F₅² = 64 + 25 = 89.
module Combinatorics.LucasSequenceExample where

open import Data.Integer.Base using (+_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.LucasSequence +-*-commutativeRing (+ 1) (+ 1)

f10 : U 10 ≡ + 55
f10 = refl

f11 : U 11 ≡ + 89
f11 = doubling-odd 5
