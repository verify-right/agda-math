{-# OPTIONS --safe --without-K #-}
-- For the bent function f(x₁, x₂) = (−1)^(x₁x₂) with spectrum (2, 2, 2, −2),
-- shifting the input by r = 11 multiplies coefficient u by χ_u(11).
module Bits.WalshShiftExample where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Bits.Walsh +-*-commutativeRing

f : Bits 2 → ℤ
f (a ∷ b ∷ []) = sign (a ∧ b)

r : Bits 2
r = true ∷ true ∷ []

points : List (Bits 2)
points = (false ∷ false ∷ []) ∷ (true ∷ false ∷ []) ∷ (false ∷ true ∷ []) ∷ (true ∷ true ∷ []) ∷ []

shifted : map (W (λ x → f (x ⊕ r))) points ≡ + 2 ∷ -[1+ 1 ] ∷ -[1+ 1 ] ∷ -[1+ 1 ] ∷ []
shifted = refl
