{-# OPTIONS --safe --without-K #-}
-- Monic irreducible polynomials over 𝔽₂, counted by trial division:
-- I(1) = 2, I(2) = 1 (X² + X + 1), I(3) = 2, I(4) = 3, I(5) = 6, matching
-- Gauss's formula n·I(n) = Σ_{e ∣ n} μ(n/e) 2^e (2, 4 − 2, 8 − 2, 16 − 4, 32 − 2).
module Algebra.Polynomial.IrreducibilityExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₂ : CommutativeRing _ _
𝔽₂ = ring (modular 1) (from-yes (laws? (modular 1)))

open CommutativeRing 𝔽₂ using (isCommutativeRing; _*_; 1#)

inverse : ∀ x → x ≢ 0F → ∃ λ y → x * y ≡ 1#
inverse 0F nz with () ← nz refl
inverse 1F _ = 1F , refl

complete : ∀ (a : Fin 2) → a ∈ (0F ∷ 1F ∷ [])
complete 0F = here refl
complete 1F = there (here refl)


open import Algebra.Polynomial.Irreducibility isCommutativeRing _≟_ inverse (λ ()) (0F ∷ 1F ∷ []) complete

I₁ : irreducible-count 1 ≡ 2
I₁ = refl

I₂ : irreducible-count 2 ≡ 1
I₂ = refl

I₃ : irreducible-count 3 ≡ 2
I₃ = refl

I₄ : irreducible-count 4 ≡ 3
I₄ = refl

I₅ : irreducible-count 5 ≡ 6
I₅ = refl
