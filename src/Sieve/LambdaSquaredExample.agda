{-# OPTIONS --safe --without-K #-}
-- Two events on four equally weighted samples x(ω) ∈ {00, 10, 01, 11}.
-- With λ_∅ = 1, λ_{1} = λ_{2} = −1/2 and λ_{12} = 0, the majorant
-- (1 − x₁/2 − x₂/2)² takes the values 1, 1/4, 1/4, 0; the moment form of
-- the bound is 3/2, while exactly one sample has no event.
module Sieve.LambdaSquaredExample where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; 1ℚ; _≤_; _*_)
import Data.Rational.Properties as QP
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)
open import Algebra.RationalOrder using (ordered; square-nonneg)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)
open import Bits.Walsh QP.+-*-commutativeRing using (Bits; Σ)
open import Sieve.LambdaSquared QP.+-*-commutativeRing
open Majorant ordered square-nonneg

x : Fin 4 → Bits 2
x zero = false ∷ false ∷ []
x (suc zero) = true ∷ false ∷ []
x (suc (suc zero)) = false ∷ true ∷ []
x (suc (suc (suc zero))) = true ∷ true ∷ []

w : Fin 4 → ℚ
w _ = 1ℚ

λ′ : Bits 2 → ℚ
λ′ (false ∷ false ∷ []) = 1ℚ
λ′ (true ∷ true ∷ []) = 0ℚ
λ′ _ = -[1+ 0 ] / 2

bound-value : Σ (λ S → Σ (λ T → λ′ S * λ′ T * moment w x (S ∪ T))) ≡ + 3 / 2
bound-value = refl

no-event : sum (λ ω → w ω * indicator (none (x ω))) ≡ 1ℚ
no-event = refl

bound : 1ℚ ≤ + 3 / 2
bound = sieve-bound w x λ′ (λ _ → toWitness {a? = 0ℚ QP.≤? 1ℚ} _) refl
