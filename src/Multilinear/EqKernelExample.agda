{-# OPTIONS --safe --without-K #-}
-- The equality kernel over ℤ: on Boolean points it tests equality, and at
-- (2, 3), (5, 7) both sides of `eq-product` are (10 + 4)(21 + 12) = 462.
module Multilinear.EqKernelExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Multilinear.EqKernel +-*-commutativeRing

same : eq (+ 1 ∷ + 0 ∷ []) (+ 1 ∷ + 0 ∷ []) ≡ + 1
same = refl

different : eq (+ 1 ∷ + 0 ∷ []) (+ 0 ∷ + 0 ∷ []) ≡ + 0
different = refl

generic : eq (+ 2 ∷ + 3 ∷ []) (+ 5 ∷ + 7 ∷ []) ≡ + 462
generic = refl

factored : eq-factors (+ 2 ∷ + 3 ∷ []) (+ 5 ∷ + 7 ∷ []) ≡ + 462
factored = refl
