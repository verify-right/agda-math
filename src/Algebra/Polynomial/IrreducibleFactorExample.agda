{-# OPTIONS --safe --without-K #-}
-- An irreducible factor of X³ + 1 = (X + 1)(X² + X + 1) over 𝔽₂: the
-- search tries candidates from degree 2 down and returns X² + X + 1.
module Algebra.Polynomial.IrreducibleFactorExample where

open import Data.Fin.Patterns using (0F; 1F)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (zero; suc; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.IrreducibilityExample using (𝔽₂; inverse; complete)
open CommutativeRing 𝔽₂ using (isCommutativeRing)
open import Algebra.Polynomial.Degree isCommutativeRing _≟_ using (degree-at)
open import Algebra.Polynomial.IrreducibleFactor isCommutativeRing _≟_ inverse (λ ()) (0F ∷ 1F ∷ []) complete

cube+1 : List (Fin 2)
cube+1 = 1F ∷ 0F ∷ 0F ∷ 1F ∷ []

factor : IrreducibleFactor cube+1
factor = irreducible-factor cube+1 2 (degree-at (λ ()) λ { (suc (suc (suc (suc n)))) _ → refl ; (suc zero) (s≤s ()) ; (suc (suc zero)) (s≤s (s≤s ())) ; (suc (suc (suc zero))) (s≤s (s≤s (s≤s ()))) })

quadratic : IrreducibleFactor.g factor ≡ 1F ∷ 1F ∷ 1F ∷ []
quadratic = refl
