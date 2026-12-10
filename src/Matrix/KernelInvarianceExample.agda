{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₂ = (Bool, xor, ∧): A = (1 1 0) has kernel {000, 110, 001, 111}
-- of size 4. With U = (1) and V the permutation matrix swapping the
-- last two coordinates, UAV = (1 0 1) also has 4 kernel vectors, as
-- `kernel-invariant` predicts.
module Matrix.KernelInvarianceExample where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring xor-∧-commutativeRing)
open import Matrix.Equivalence xor-∧-commutativeRing using (Invertible)
open import Matrix.KernelInvariance xor-∧-commutativeRing
open import Counting.Finite using (count; vectors)

𝔽₂ : FiniteRing
𝔽₂ = record
  { N = 2
  ; decode = λ { zero → false ; (suc zero) → true }
  ; encode = λ { false → zero ; true → suc zero }
  ; decode-encode = λ { false → refl ; true → refl }
  ; encode-decode = λ { zero → refl ; (suc zero) → refl }
  ; encode-cong = λ { refl → refl } }

A : Matrix 1 3
A _ zero = true
A _ (suc zero) = true
A _ (suc (suc zero)) = false

V : Matrix 3 3
V zero zero = true
V (suc zero) (suc (suc zero)) = true
V (suc (suc zero)) (suc zero) = true
V _ _ = false

V² : V · V ≋ I
V² zero zero = refl
V² zero (suc zero) = refl
V² zero (suc (suc zero)) = refl
V² (suc zero) zero = refl
V² (suc zero) (suc zero) = refl
V² (suc zero) (suc (suc zero)) = refl
V² (suc (suc zero)) zero = refl
V² (suc (suc zero)) (suc zero) = refl
V² (suc (suc zero)) (suc (suc zero)) = refl

v : Invertible V
v = record { inverse = V ; left = V² ; right = V² }

u : Invertible (I {1})
u = record { inverse = I ; left = λ { zero zero → refl } ; right = λ { zero zero → refl } }

four : count (vectors 2 3) (kernel? 𝔽₂ A) ≡ 4
four = refl

same : count (vectors 2 3) (kernel? 𝔽₂ (I · A · V)) ≡ count (vectors 2 3) (kernel? 𝔽₂ A)
same = kernel-invariant 𝔽₂ A u v
