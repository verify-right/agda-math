{-# OPTIONS --safe --without-K #-}
-- Registers o, a, b = 0, 1, 2 over ℤ, inputs x₀ = 3, x₁ = 4, initial
-- contents 10, 20, 30. Loading x₀ into a and x₁ into b and combining them
-- with `mul` adds x₀x₁ = 12 to rₒ and restores r_a and r_b.
module Catalytic.ProductExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using ([]; _∷_; length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Catalytic.Registers +-*-commutativeRing (_≟_ {3}) (Fin 2)
open import Catalytic.Product +-*-commutativeRing (_≟_ {3}) (Fin 2)

o a b : Fin 3
o = zero
a = suc zero
b = suc (suc zero)

x : Input
x zero = + 3
x (suc zero) = + 4

τ : State
τ zero = + 10
τ (suc zero) = + 20
τ (suc (suc zero)) = + 30

product : Program
product = mul {o} {a} {b} (λ ()) (λ ()) (λ ()) (addInput a (+ 1) zero ∷ []) (addInput b (+ 1) (suc zero) ∷ [])

result-o : exec x τ product o ≡ + 22
result-o = refl

result-a : exec x τ product a ≡ + 20
result-a = refl

result-b : exec x τ product b ≡ + 30
result-b = refl

size : length product ≡ 8
size = refl
