{-# OPTIONS --safe --without-K #-}
-- Over ℤ with α = 4, ℓ = d = 3, N = 2: 3 ∣ 4 − 1, so 3² divides
-- Σ_{i<9} 4ⁱ = (4⁹ − 1)/3 = 87381 = 9 · 9709.
module NumberTheory.GeometricSumExample where

open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Definitions.RawMagma (CommutativeRing.*-rawMagma +-*-commutativeRing) using (_∣_; _,_)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring +-*-commutativeRing) using (_^_)
open import NumberTheory.GeometricSum +-*-commutativeRing

value : geom (+ 4) 9 ≡ + 87381
value = refl

divisible : (+ 3) ^ 2 ∣ geom (+ 4) 9
divisible = geom-divisible {+ 3} (+ 4) 3 2 (+ 1 , refl) (+ 1 , refl)
