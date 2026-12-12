{-# OPTIONS --safe --without-K #-}
-- √2 modulo 7 lifted to modulo 49, over ℤ.
-- f = x² − 2, a = 3: f(3) = 7 = 7·1, f′(3) = 6 and 6·6 = 1 + 7·5.
-- The step is h = −42, so a + h = −39, and f(−39) = 1519 = 49·31.
module Algebra.HenselStepExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _*_)
import Data.Integer.Properties as ℤP
open import Data.Vec.Base using (_∷_; [])
open import Data.Product.Base using (_×_; _,_)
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

-- Newton from 7² to 7⁴: f(−39) = 49·31, f′(−39) = −78 and
-- (−78)·27 = 1 + 49·(−43), so −39 − 49·31·27 = −41052 is a root mod 2401.
newton-point : step f -[1+ 38 ] (+ 49) (+ 49) (+ 1) (+ 31) (+ 27) -[1+ 42 ] + -[1+ 38 ] ≡ -[1+ 41051 ]
newton-point = refl

newton-step = newton f -[1+ 38 ] (+ 49) (+ 31) (+ 27) -[1+ 42 ] refl refl

-- Two iterations with the fixed inverse v = 6 of f′(3) mod 7:
-- 3 ↦ −39 ↦ −9153, a root of x² − 2 modulo 7³ (residual 244249).
start : Lifted f (+ 7) (+ 6) 1
start = record { point = + 3 ; residual = + 1 ; unit-error = + 5 ; is-root = refl ; is-unit = refl }

cube : Lifted f (+ 7) (+ 6) 3
cube = hensel f (+ 7) (+ 6) 2 0 start

cube-point : _≡_ {A = ℤ × ℤ} (Lifted.point cube , Lifted.residual cube) (-[1+ 9152 ] , + 244249)
cube-point = refl
