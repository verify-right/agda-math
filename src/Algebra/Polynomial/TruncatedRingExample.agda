{-# OPTIONS --safe --without-K #-}
-- Over ℤ/4: (1 + X)(1 + 3X) = 1 + 3X² ≡ 1 modulo X², so 1 + X is a unit in
-- (ℤ/4)[X]/(X²). The element 2 is nilpotent (2² = 0), and evaluation at 2
-- respects equality modulo X²: both sides evaluate to 1.
module Algebra.Polynomial.TruncatedRingExample where

open import Data.Nat.Base using (zero; suc; s≤s; z≤n)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

ℤ/4 : CommutativeRing _ _
ℤ/4 = ring (modular 3) (from-yes (laws? (modular 3)))

open CommutativeRing ℤ/4 using (isCommutativeRing)
open import Algebra.Polynomial.Base isCommutativeRing
open import Algebra.Polynomial.TruncatedRing isCommutativeRing
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring ℤ/4) using (_^_)

unit : ((1F ∷ 1F ∷ []) *ₚ (1F ∷ 3F ∷ [])) ≈[ 2 ] (1F ∷ [])
unit = agree λ { zero _ → refl ; (suc zero) _ → refl ; (suc (suc _)) (s≤s (s≤s ())) }

nilpotent : 2F ^ 2 ≡ 0F
nilpotent = refl

values : eval ((1F ∷ 1F ∷ []) *ₚ (1F ∷ 3F ∷ [])) 2F ≡ eval (1F ∷ []) 2F
values = eval-agree 2 2F nilpotent unit
