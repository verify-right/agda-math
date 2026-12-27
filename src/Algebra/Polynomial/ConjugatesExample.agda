{-# OPTIONS --safe --without-K #-}
-- In 𝔽₄ = 𝔽₂[X]/(X² + X + 1), Frobenius φ(x) = x² is a ring endomorphism
-- (characteristic 2, `Algebra.Frobenius`). The orbit of α = X is
-- {X, X²} (φ²(X) = X, `period`), and (Y − X)(Y − X²) = Y² + Y + 1
-- (`minimal`): its coefficients are φ-fixed, i.e. lie in 𝔽₂.
module Algebra.Polynomial.ConjugatesExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (prime?)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.List.Base using (List; []; _∷_)
open import Data.Vec.Base as Vec using (Vec)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.CanonicalQuotientExample using (𝔽₄; 𝔽₄-field; f-degree)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Properties using (≡-dec)
import Relation.Nullary

_≟₄_ : (x y : 𝔽₄) → Relation.Nullary.Dec (x ≡ y)
_≟₄_ = ≡-dec _≟_

K : CommutativeRing _ _
K = record { isCommutativeRing = 𝔽₄-field }

open CommutativeRing K using (_*_; _+_)
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring K) using (_×_)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring K) using (_^_)
open import Algebra.Frobenius K

open Characteristic (from-yes (prime? 2)) refl using (frobenius-+; frobenius-*; one^)

φ : 𝔽₄ → 𝔽₄
φ x = x ^ 2

open import Algebra.Polynomial.Conjugates 𝔽₄-field φ frobenius-+ frobenius-* (one^ 2)

α : 𝔽₄
α = 0F Vec.∷ 1F Vec.∷ Vec.[]

period : iter 2 α ≡ α
period = refl

open import Algebra.Polynomial.Base 𝔽₄-field using (Poly; _≈ₚ_; coeff)
open import Algebra.Polynomial.Degree 𝔽₄-field _≟₄_ using (_≈?_)

one : 𝔽₄
one = 1F Vec.∷ 0F Vec.∷ Vec.[]

minimal : orbit-poly (orbit α 2) ≈ₚ (one ∷ one ∷ one ∷ [])
minimal = from-yes (orbit-poly (orbit α 2) ≈? (one ∷ one ∷ one ∷ []))

-- The fixed-coefficient theorem applies. It is stated for a variable β, so that
-- checking the type does not compute in 𝔽₄.
fixed : ∀ β → iter 2 β ≡ β → ∀ n → φ (coeff (orbit-poly (orbit β 2)) n) ≡ coeff (orbit-poly (orbit β 2)) n
fixed β = fixed-coefficients β 1

fixed-α = fixed α period
