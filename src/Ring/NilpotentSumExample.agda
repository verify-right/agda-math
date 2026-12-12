{-# OPTIONS --safe --without-K #-}

-- In ℤ/8: 2³ = 0 and 4² = 0, so (2 + 4)⁵ = 6⁵ = 0.
module Ring.NilpotentSumExample where

open import Relation.Binary.PropositionalEquality using (refl)
open import Modular.Ring 6 using (commutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing commutativeRing using (_≈_; _+_; 0#)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring commutativeRing) using (_^_)
open import Ring.NilpotentSum commutativeRing

six-nilpotent : (2 + 4) ^ 5 ≈ 0#
six-nilpotent = sum-nilpotent {x = 2} {y = 4} {j = 3} {k = 2} refl refl
