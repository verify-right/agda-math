{-# OPTIONS --safe --without-K #-}
-- Shortest recurrences over 𝔽₇ by `synthesize`: the Fibonacci sequence
-- 1, 1, 2, 3, 5, 1 has length 2 (aₙ = aₙ₋₁ + aₙ₋₂, connection 1 − X − X²),
-- and the sequence 0, 1 has length 2, not 1
-- (`NormalizationCounterexample`). Checked by `refl`.
module Algebra.Polynomial.RecurrenceSynthesisExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; s≤s; z≤n)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₇ : CommutativeRing _ _
𝔽₇ = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing 𝔽₇ using (isCommutativeRing; _*_; 1#)

inverse : ∀ x → x ≢ 0F → ∃ λ y → x * y ≡ 1#
inverse 0F nz with () ← nz refl
inverse 1F _ = 1F , refl
inverse 2F _ = 4F , refl
inverse 3F _ = 5F , refl
inverse 4F _ = 2F , refl
inverse 5F _ = 3F , refl
inverse 6F _ = 6F , refl

open import Algebra.Polynomial.Base isCommutativeRing using (Poly; coeff)
open import Algebra.Polynomial.RecurrenceSynthesis isCommutativeRing _≟_ inverse (λ ()) using (synthesize; Synthesis)

fib : Poly
fib = 1F ∷ 1F ∷ 2F ∷ 3F ∷ 5F ∷ 1F ∷ []

fib-length : Synthesis.length (synthesize fib 6) ≡ 2
fib-length = refl

fib-connection : coeff (Synthesis.connection (synthesize fib 6)) 1 ≡ 6F
fib-connection = refl

zero-one : Synthesis.length (synthesize (0F ∷ 1F ∷ []) 2) ≡ 2
zero-one = refl
