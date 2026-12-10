{-# OPTIONS --safe --without-K #-}
-- The group algebra of ℤ/3 with natural-number coefficients:
-- f = δ₀ + 2δ₁, h = δ₁: (f ∗ h)(2) = f(1)·h(1) = 2, and ∗ is associative.
module Algebra.GroupAlgebraExample where

open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

ℤ₃ : CommutativeRing _ _
ℤ₃ = ring (modular 2) (from-yes (laws? (modular 2)))
open CommutativeRing ℤ₃ using (_+_; -_; 0#; +-assoc; +-identityˡ; +-identityʳ; -‿inverseˡ; -‿inverseʳ)

open import Algebra.GroupAlgebra ℕP.+-*-commutativeSemiring _+_ -_ 0# +-assoc +-identityˡ +-identityʳ -‿inverseˡ -‿inverseʳ

f h k : Fin 3 → ℕ
f 0F = 1
f 1F = 2
f 2F = 0
h 1F = 1
h _ = 0
k 0F = 3
k _ = 1

value : (f ✶ h) 2F ≡ 2
value = refl

associative : ((f ✶ h) ✶ k) 0F ≡ (f ✶ (h ✶ k)) 0F
associative = assoc✶ f h k 0F
