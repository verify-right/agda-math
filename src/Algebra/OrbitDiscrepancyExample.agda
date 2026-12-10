{-# OPTIONS --safe --without-K #-}
-- Masks 0, 1 in one orbit, mask 2 alone; p = (1, 0, 1/2), orbit means
-- (1/2, 1/2): Σ(p² − m²) = 1/2 = Σ(p − m)² (`identity`).
module Algebra.OrbitDiscrepancyExample where

open import Data.Rational.Base using (ℚ; ½; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Relation.Binary.PropositionalEquality using (refl)
open import Algebra.OrbitDiscrepancy QP.+-*-commutativeRing

o : Fin 3 → Fin 2
o 2F = 1F
o _ = 0F

p : Fin 3 → ℚ
p 0F = 1ℚ
p 1F = 0ℚ
p 2F = ½

m : Fin 2 → ℚ
m _ = ½

centred : Centred o p m
centred 0F = refl
centred 1F = refl

identity : _
identity = orbit-discrepancy o p m centred (λ _ → 1ℚ)
