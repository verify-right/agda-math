{-# OPTIONS --safe --without-K #-}
-- Walsh spectrum of x₁x₂ (the bent function on 𝔽₂²) in ℤ, as ±1 values:
-- every coefficient has absolute value 2 = 2^(n/2).
module Bits.WalshExample where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Bits.Walsh +-*-commutativeRing

-- (−1)^(x₁x₂).
f : Bits 2 → ℤ
f (a ∷ b ∷ []) = sign (a ∧ b)

points : List (Bits 2)
points = (false ∷ false ∷ []) ∷ (true ∷ false ∷ []) ∷ (false ∷ true ∷ []) ∷ (true ∷ true ∷ []) ∷ []

spectrum : map (W f) points ≡ + 2 ∷ + 2 ∷ + 2 ∷ -[1+ 1 ] ∷ []
spectrum = refl

back : map (W (W f)) points ≡ map (λ x → + 4 Data.Integer.Base.* f x) points
back = refl
