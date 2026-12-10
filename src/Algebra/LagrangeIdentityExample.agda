{-# OPTIONS --safe --without-K #-}
-- a = (1, 2, 3), b = (4, 5, 6): 14 · 77 − 32² = 54 = 3² + 6² + 3².
module Algebra.LagrangeIdentityExample where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base as ℕ using ()
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.LagrangeIdentity +-*-commutativeRing using (lower)

a b : Fin 3 → ℤ
a i = + ℕ.suc (toℕ i)
b i = + (4 ℕ.+ toℕ i)

defect : lower (λ i j → (a i * b j - a j * b i) * (a i * b j - a j * b i)) ≡ + 54
defect = refl
