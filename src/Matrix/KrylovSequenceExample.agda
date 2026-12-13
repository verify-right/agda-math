{-# OPTIONS --safe --without-K #-}
-- Scalar sequences u·Nᵏv over 𝔽₇ for the nilpotent N = [[0,1],[0,0]], v = (0,1),
-- u = (0,1): the sequence is 1, 0, 0, 0 with shortest recurrence of length 1,
-- while the vector annihilator is X² (L = 2). Both checked by `refl`.
-- (Minimal annihilators over 𝔽₇ for the nilpotent matrix N = [[0,1],[0,0]]
-- and the rotation-like matrix R = [[0,1],[1,0]] (R² = I):
--   v = (0,1): N v = (1,0), N²v = 0, so L = 2 and p = X².
--   v = (1,0): N v = 0, so L = 1 and p = X.
--   v = 0: L = 0 and p = 1 (the empty family is independent).
--   R with v = (1,0): R²v = v, so L = 2 and p = X² − 1.

module Matrix.KrylovSequenceExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable using (from-yes)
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

N R : Fin 2 → Fin 2 → Fin 7
N 0F 0F = 0F
N 0F 1F = 1F
N 1F _ = 0F
R 0F 0F = 0F
R 0F 1F = 1F
R 1F 0F = 1F
R 1F 1F = 0F

vec : Fin 7 → Fin 7 → Fin 2 → Fin 7
vec a b 0F = a
vec a b 1F = b

import Matrix.Krylov isCommutativeRing inverse (λ ()) N (vec 0F 1F) as K
open import Matrix.KrylovSequence isCommutativeRing inverse (λ ()) N (vec 0F 1F) using (module Recurrence)
open import Algebra.Polynomial.RecurrenceSynthesis isCommutativeRing _≟_ inverse (λ ()) using (synthesize; Synthesis)

open Recurrence K.krylov (vec 0F 1F) 4 using (a)

vector-annihilator-degree : K.Annihilator.L K.krylov ≡ 2
vector-annihilator-degree = refl

scalar-recurrence-length : Synthesis.length (synthesize a 4) ≡ 1
scalar-recurrence-length = refl
