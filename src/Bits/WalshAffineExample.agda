{-# OPTIONS --safe --without-K #-}
-- A = [[1,1,0],[0,1,1]] : 𝔽₂³ → 𝔽₂²; for u = 11, Aᵀu = 101, so
-- χ_11(A x) = χ_101(x) = (−1)^(x₁ + x₃).
module Bits.WalshAffineExample where

open import Data.Bool.Base using (true; false)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Bits.WalshAffine +-*-commutativeRing

A : Matrix 2 3
A = (true ∷ true ∷ false ∷ []) ∷ (false ∷ true ∷ true ∷ []) ∷ []

pullback : transpose A (true ∷ true ∷ []) ≡ true ∷ false ∷ true ∷ []
pullback = refl

image : apply A (true ∷ false ∷ false ∷ []) ≡ true ∷ false ∷ []
image = refl
