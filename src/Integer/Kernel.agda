{-# OPTIONS --safe --without-K #-}
-- Integer kernel vectors from the Hermite normal form of the transpose:
-- if U·Aᵀ = H and row i of H is zero, then A·uᵢ = 0 for the row uᵢ of U.
-- Soundness is proved; that these vectors span the integer kernel is not.
module Integer.Kernel where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (all?)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; mapMaybe; allFin)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (U; row-certificate)
open import Integer.Hermite using (hermite; H; row-equivalent)

record KernelVector {m n} (A : Matrix m n) : Set where
  field
    vector : Fin n → ℤ
    in-kernel : ∀ j → sum (λ l → A j l ℤ.* vector l) ≡ + 0
open KernelVector public

kernel : ∀ {m n} (A : Matrix m n) → List (KernelVector A)
kernel {m} {n} A = mapMaybe candidate (allFin n)
  where
  R = hermite (A ᵀ)
  candidate : Fin n → Maybe (KernelVector A)
  candidate i with all? (λ j → H R i j ZP.≟ + 0)
  ... | no _ = nothing
  ... | yes z = just record
    { vector = U (row-equivalent R) i
    ; in-kernel = λ j → trans (sum-cong-≋ {n} (λ l → ZP.*-comm (A j l) _))
        (trans (row-certificate (row-equivalent R) i j) (z j)) }
