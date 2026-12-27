{-# OPTIONS --safe --without-K #-}
-- u₀ = (1, 2), u₁ = (2, 1) and c = (1, −1): the form of the Gram kernel is
-- ‖u₀ − u₁‖² = 2, and the product kernel ⟨u_x, u_y⟩² has form
-- 25 − 16 − 16 + 25 = 18; both are certified nonnegative.
module Algebra.GramKernelExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _≤_; _*_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.IntegerRational using (ordered; square-nonneg)
open import Algebra.GramKernel ZP.+-*-commutativeRing ordered square-nonneg
open import Algebra.GramProduct ZP.+-*-commutativeRing using (inner)

u : Fin 2 → Fin 2 → ℤ
u zero zero = + 1
u zero (suc _) = + 2
u (suc _) zero = + 2
u (suc _) (suc _) = + 1

c : Fin 2 → ℤ
c zero = + 1
c (suc _) = -[1+ 0 ]

gram-value : form (λ x y → inner (u x) (u y)) c ≡ + 2
gram-value = refl

product-value : form (λ x y → inner (u x) (u y) * inner (u x) (u y)) c ≡ + 18
product-value = refl

nonneg : + 0 ≤ form (λ x y → inner (u x) (u y) * inner (u x) (u y)) c
nonneg = product-positive u u c
