{-# OPTIONS --safe --without-K #-}
-- K = 𝔽₅ and ψ(a) = 3^a in 𝔽₁₁ (3 has order 5 modulo 11). One-variable
-- orthogonality and additivity are checked exhaustively; then for
-- z ∈ 𝔽₅², Σ_x ψ(z·x) = [z = 0]·25 (`plane`). For z = (0, 0) the value
-- is 25 = 3 in 𝔽₁₁ (`zero-vector`), for z = (1, 2) it is 0 (`nonzero`).
module Fourier.DotProductExample where

open import Data.Nat.Base as ℕ using (ℕ; _%_)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 9F)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Nat.DivMod using (m%n<n)
open import Relation.Nullary using (does)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₁₁ : CommutativeRing _ _
𝔽₁₁ = ring (modular 10) (from-yes (laws? (modular 10)))

open CommutativeRing 𝔽₁₁ using (_*_; 1#)

_+₅_ _*₅_ : Fin 5 → Fin 5 → Fin 5
a +₅ b = fromℕ< (m%n<n (toℕ a ℕ.+ toℕ b) 5)
a *₅ b = fromℕ< (m%n<n (toℕ a ℕ.* toℕ b) 5)

ψ : Fin 5 → Fin 11
ψ 0F = 1F
ψ 1F = 3F
ψ 2F = 9F
ψ 3F = 5F
ψ 4F = 4F

additive : ∀ a b → ψ (a +₅ b) ≡ ψ a * ψ b
additive = from-yes (all? λ a → all? λ b → ψ (a +₅ b) ≟ ψ a * ψ b)

open import Fourier.DotProduct 𝔽₁₁ _+₅_ _*₅_ 0F ψ additive refl
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring 𝔽₁₁) using (sum)
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring 𝔽₁₁) using (_×_)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring 𝔽₁₁) using (_^_)
open import Fourier.CharacterSum 𝔽₁₁ using (sumVec)

orthogonal : ∀ z → sum {5} (λ t → ψ (z *₅ t)) ≡ ind (does (z ≟ 0F)) * (5 × 1#)
orthogonal = from-yes (all? λ z → sum {5} (λ t → ψ (z *₅ t)) ≟ ind (does (z ≟ 0F)) * (5 × 1#))

plane : ∀ z → sumVec 2 (λ x → ψ (dot z x)) ≡ ind (all-zero z) * (5 × 1#) ^ 2
plane = dot-orthogonal orthogonal

zero-vector : sumVec 2 (λ x → ψ (dot (λ _ → 0F) x)) ≡ 3F
zero-vector = plane (λ _ → 0F)

nonzero : sumVec 2 (λ x → ψ (dot (λ { 0F → 1F ; 1F → 2F }) x)) ≡ 0F
nonzero = plane (λ { 0F → 1F ; 1F → 2F })
