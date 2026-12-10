{-# OPTIONS --safe --without-K #-}
-- v = (2, 3)ᵀ is primitive: −1·2 + 1·3 = 1. The completion is an
-- invertible integer matrix with first column (2, 3) (`first`); its second
-- column is computed by the Hermite reduction.
module Integer.PrimitiveCompletionExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Integer.PrimitiveCompletion

v : Fin 2 → Fin 1 → ℤ
v 0F _ = + 2
v 1F _ = + 3

c : Fin 2 → ℤ
c 0F = -[1+ 0 ]
c 1F = + 1

completion : Completion v
completion = complete v c refl

first : Completion.M completion 1F 0F ≡ + 3
first = refl
