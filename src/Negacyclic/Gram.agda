{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module Negacyclic.Gram {c ℓ} (R : CommutativeRing c ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec)
open import Negacyclic.Matrix R nf nf-correct using (matrix)
open import Negacyclic.Involution R using (conjugate)
open import Negacyclic.Entry R nf nf-correct using (transpose-conjugate)
import Algebra.Properties.Monoid.Sum +-monoid as Sum

-- The inner products of columns of the multiplication matrix.
gram : ∀ {n} → Vec Carrier n → Fin n → Fin n → Carrier
gram {n} b i j = Sum.sum (λ k → matrix b k i * matrix b k j)

gram-symmetric : ∀ {n} (b : Vec Carrier n) (i j : Fin n) →
  gram b i j ≈ gram b j i
gram-symmetric b i j = Sum.sum-cong-≋ (λ k → *-comm (matrix b k i) (matrix b k j))

-- The Gram matrix is the product of the matrices of the conjugate and of b.
gram-product : ∀ {n} (b : Vec Carrier n) (i j : Fin n) →
  gram b i j ≈ Sum.sum (λ k → matrix (conjugate b) i k * matrix b k j)
gram-product {n} b i j = Sum.sum-cong-≋ {n} (λ k → *-cong (sym (transpose-conjugate b i k)) refl)
