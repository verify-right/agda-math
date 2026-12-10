{-# OPTIONS --safe --without-K #-}
-- Frobenius on 𝔽₄₉ = 𝔽₇[X]/(X² + 1).
-- 7·1 = 0 in 𝔽₄₉, so x ↦ x⁷ is additive there (`additive`). The root X
-- of X² + 1 has Frobenius image X⁷ ≡ −X, its conjugate (`conjugate`),
-- and (X⁷)⁷ ≡ X (`period`): the Frobenius orbit of X is {X, −X}, and
-- (Y − X)(Y + X) = Y² + 1 is its minimal polynomial.
module Algebra.FrobeniusExample where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Nat.Primality using (prime?)
open import Data.Fin.Patterns using (0F; 1F; 6F)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Nullary.Decidable using (from-yes)
import Relation.Nullary.Decidable
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₇ : CommutativeRing _ _
𝔽₇ = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing 𝔽₇ using (isCommutativeRing) renaming (_*_ to _·₇_; 1# to one)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Data.Fin.Patterns using (2F; 3F; 4F; 5F)
open import Data.Nat.Base using (s≤s; z≤n)

inverse : ∀ x → x ≢ 0F → ∃ λ y → x ·₇ y ≡ one
inverse 0F nz with () ← nz refl
inverse 1F _ = 1F , refl
inverse 2F _ = 4F , refl
inverse 3F _ = 5F , refl
inverse 4F _ = 2F , refl
inverse 5F _ = 3F , refl
inverse 6F _ = 6F , refl
open import Algebra.Polynomial.Base isCommutativeRing
open import Algebra.Polynomial.Degree isCommutativeRing _≟_ hiding (module Domain)
open import Algebra.Polynomial.Congruence isCommutativeRing
open import Algebra.Polynomial.FieldQuotient isCommutativeRing _≟_ inverse using (divides?)

f : Poly
f = 1F ∷ 0F ∷ 1F ∷ []

f-degree : Degree f 2
f-degree = degree-at (λ ()) λ { (ℕ.suc (ℕ.suc (ℕ.suc n))) _ → refl
                            ; (ℕ.suc (ℕ.suc ℕ.zero)) (s≤s (s≤s ()))
                            ; (ℕ.suc ℕ.zero) (s≤s ()) }

-- Decide a congruence modulo f.
decide : ∀ a b → {_ : Relation.Nullary.Decidable.True (divides? f (a +ₚ (-ₚ b)) f-degree)} → a ≈[ f ] b
decide a b {t} = mod (Relation.Nullary.Decidable.toWitness t)

𝔽₄₉ : CommutativeRing _ _
𝔽₄₉ = quotient f

open CommutativeRing 𝔽₄₉ using (_≈_) renaming (_+_ to _⊞_)
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring 𝔽₄₉) using (_×_)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring 𝔽₄₉) using (_^_; ^-congˡ)
open import Algebra.Frobenius 𝔽₄₉

char : 7 × const 1F ≈ []
char = ≈⇒≈[] (from-yes (7 × const 1F ≈? []))

open Characteristic (from-yes (prime? 7)) char

additive : ∀ a b → (a ⊞ b) ^ 7 ≈ a ^ 7 ⊞ b ^ 7
additive = frobenius-+

conjugate : X ^ 7 ≈ (0F ∷ 6F ∷ [])
conjugate = decide (X ^ 7) (0F ∷ 6F ∷ [])

-- Applying Frobenius twice: (X⁷)⁷ ≡ (−X)⁷ ≡ X.
period : (X ^ 7) ^ 7 ≈ X
period = mod-trans (^-congˡ 7 conjugate) (decide ((0F ∷ 6F ∷ []) ^ 7) X)

-- X is a root of X² + 1 in 𝔽₄₉, so its Frobenius image X⁷ is one too.
open import Data.List.Relation.Unary.All using (All; []; _∷_)

coefficients : List Poly
coefficients = const 1F ∷ const 0F ∷ const 1F ∷ []

fixed : All (λ c → c ^ 7 ≈ c) coefficients
fixed = decide (const 1F ^ 7) (const 1F) ∷ decide (const 0F ^ 7) (const 0F) ∷ decide (const 1F ^ 7) (const 1F) ∷ []

root : horner coefficients X ≈ []
root = decide (horner coefficients X) []

conjugate-root : horner coefficients (X ^ 7) ≈ []
conjugate-root = frobenius-root coefficients fixed X root

-- Fermat in 𝔽₄₉: the prime field 𝔽₇ = {n·1} is fixed by x ↦ x⁷.
three : (3 × const 1F) ^ 7 ≈ 3 × const 1F
three = fermat 3
