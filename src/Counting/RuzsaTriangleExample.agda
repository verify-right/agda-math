{-# OPTIONS --safe --without-K #-}
-- ℤ/5 with A = {0, 1}, B = {0, 2}, C = {0, 1, 3}:
--   A − C = {0, 1, 2, 3, 4}, A − B = {0, 1, 3, 4}, B − C = {0, 1, 2, 4},
--   |A − C|·|B| = 10 ≤ 16 = |A − B|·|B − C|.
module Counting.RuzsaTriangleExample where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F)
open import Data.Nat.Base using (_≤_; _*_)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Fourier.CyclicGroup 4 using (cyclic)
open import Counting.RuzsaTriangle cyclic
open import Counting.ProductInjection using (size)

A B C : Subset
A 0F = true
A 1F = true
A _ = false
B 0F = true
B 2F = true
B _ = false
C 0F = true
C 1F = true
C 3F = true
C _ = false

open import Data.Vec.Base using (Vec; _∷_; [])
sizes : size (difference A C) ∷ size B ∷ size (difference A B) ∷ size (difference B C) ∷ [] ≡ 5 ∷ 2 ∷ 4 ∷ 4 ∷ []
sizes = refl

bound : size (difference A C) * size B ≤ size (difference A B) * size (difference B C)
bound = ruzsa-triangle A B C
