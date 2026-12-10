{-# OPTIONS --safe --without-K #-}
-- Over ℤ with p = 2: A = (2 4) has entries divisible by 2¹ and 2², and
-- B = (6 8)ᵀ by 2¹ and 2³. Then AB = 12 + 32 = 44 is divisible by
-- 2^min(1+1, 2+3) = 4, with quotient 11.
module Matrix.DivisibilityBudgetExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (ℕ; s≤s; z≤n)
open import Data.Product.Base using (_,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.DivisibilityBudget +-*-commutativeRing

A : Fin 1 → Fin 2 → ℤ
A _ zero = + 2
A _ (suc zero) = + 4

B : Fin 2 → Fin 1 → ℤ
B zero _ = + 6
B (suc zero) _ = + 8

α : Fin 1 → Fin 2 → ℕ
α _ zero = 1
α _ (suc zero) = 2

β : Fin 2 → Fin 1 → ℕ
β zero _ = 1
β (suc zero) _ = 3

hA : ∀ i j → (+ 2) ^ α i j ∣ A i j
hA _ zero = + 1 , refl
hA _ (suc zero) = + 1 , refl

hB : ∀ j l → (+ 2) ^ β j l ∣ B j l
hB zero _ = + 3 , refl
hB (suc zero) _ = + 1 , refl

divisible : (+ 2) ^ 2 ∣ _
divisible = product-budget (+ 2) A B α β hA hB 2 zero zero
  (λ { zero → s≤s (s≤s z≤n) ; (suc zero) → s≤s (s≤s z≤n) })

quotient : proj₁ divisible ≡ + 11
quotient = refl
