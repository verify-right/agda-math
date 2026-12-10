{-# OPTIONS --safe --without-K #-}
-- Over ℤ on subsets of {1, 2}: f(∅) = 1, f{1} = 2, f{2} = 3, f{1,2} = 4.
-- ζf = (1, 3, 4, 10) and μ(ζf) = f; μf{1,2} = 4 − 2 − 3 + 1 = 0.
module Sieve.SubsetMoebiusExample where

open import Data.Bool.Base using (true; false)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Bits.Walsh +-*-commutativeRing using (Bits)
open import Sieve.SubsetMoebius +-*-commutativeRing

f : Bits 2 → ℤ
f (false ∷ false ∷ []) = + 1
f (true ∷ false ∷ []) = + 2
f (false ∷ true ∷ []) = + 3
f (true ∷ true ∷ []) = + 4

full : zeta f (true ∷ true ∷ []) ≡ + 10
full = refl

one : zeta f (true ∷ false ∷ []) ≡ + 3
one = refl

inverse : moebius (zeta f) (true ∷ true ∷ []) ≡ + 4
inverse = moebius-zeta f (true ∷ true ∷ [])

alternating : moebius f (true ∷ true ∷ []) ≡ + 0
alternating = refl
