{-# OPTIONS --safe --without-K #-}
-- √2 modulo 7 lifted to modulo 49, over ℤ.
-- f = x² − 2, a = 3: f(3) = 7 = 7·1, f′(3) = 6 and 6·6 = 1 + 7·5.
-- The step is h = −42, so a + h = −39, and f(−39) = 1519 = 49·31.
module Algebra.HenselStepExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _*_)
import Data.Integer.Properties as ℤP
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.HenselStep ℤP.+-*-commutativeRing

f = -[1+ 1 ] ∷ + 0 ∷ + 1 ∷ []

derivative-at-3 : derivative f (+ 3) ≡ + 6
derivative-at-3 = refl

lifted : step f (+ 3) (+ 7) (+ 7) (+ 1) (+ 1) (+ 6) (+ 5) + + 3 ≡ -[1+ 38 ]
lifted = refl

witness-value : witness f (+ 3) (+ 7) (+ 7) (+ 1) (+ 1) (+ 6) (+ 5) ≡ + 31
witness-value = refl

-- f(−39) = 49·31, by the theorem.
root-mod-49 = lift f (+ 3) (+ 7) (+ 7) (+ 1) (+ 1) (+ 6) (+ 5) refl refl refl
