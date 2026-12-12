{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₂ = (Bool, xor, ∧): the hypergraph product of the length-3
-- repetition code's check matrix with itself (13 qubits) is a CSS code.
module Codes.HypergraphProductExample where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Bool.Properties using (xor-∧-commutativeRing; xor-same)
open import Data.Fin.Base using (Fin; zero; suc)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.HypergraphProduct (CommutativeRing.commutativeSemiring xor-∧-commutativeRing)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring xor-∧-commutativeRing) using (_·_; _ᵀ; _≋_; O)

-- Rows 110 and 011.
H : Fin 2 → Fin 3 → Bool
H zero zero = true
H zero (suc zero) = true
H zero (suc (suc zero)) = false
H (suc zero) zero = false
H (suc zero) (suc zero) = true
H (suc zero) (suc (suc zero)) = true

commuting : H-X H H · H-Z H H ᵀ ≋ O
commuting = css H H xor-same

-- One entry, computed: row 0 of H_X against row 0 of H_Z.
_ : (H-X H H · H-Z H H ᵀ) zero zero ≡ false
_ = refl
