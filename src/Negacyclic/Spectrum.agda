{-# OPTIONS --safe --without-K #-}
-- Evaluation at a root x of Xⁿ + 1 turns the multiplication matrix of b
-- into multiplication by b(x). For roots x₀, …, x_(n-1) (as in a
-- number-theoretic transform or a CRT decomposition), the evaluation map
-- therefore sends matrix b to the diagonal matrix of the values b(x_k).
open import Algebra.Bundles using (CommutativeRing)
module Negacyclic.Spectrum {c ℓ} (R : CommutativeRing c ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R
open import Data.Vec.Base using (Vec; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
import Relation.Binary.PropositionalEquality as E
open import Polynomial.Negacyclic R nf nf-correct using (eval; eval-cong; negacyclic-mul-eval; _^_; mul)
open import Negacyclic.Matrix R nf nf-correct using (matrix; apply; correct)

-- The coefficient vector of the product, read from the matrix.
product : ∀ {n} → Vec Carrier n → Vec Carrier n → Vec Carrier n
product b a = tabulate (apply (matrix b) a)

eval-product : ∀ {n} (b a : Vec Carrier n) x → x ^ n ≈ - 1# →
  eval (product b a) x ≈ eval a x * eval b x
eval-product {n} b a x root = trans
  (eval-cong (product b a) (mul a b) (λ i → trans (reflexive (lookup∘tabulate (apply (matrix b) a) i)) (correct a b i)) x)
  (negacyclic-mul-eval a b x root)
