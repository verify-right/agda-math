{-# OPTIONS --safe --without-K #-}

-- Computations in ℤ[i] (d = −1) and ℤ[√2] (d = 2).
module Ring.QuadraticExtensionExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; -_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import Ring.QuadraticExtension
module G = Ring.QuadraticExtension +-*-commutativeRing (- + 1)

-- (1 + 2i)(3 + i) = 1 + 7i, and N = 5 · 10 = 50.
gauss-product : (+ 1 G.+√ + 2) G.⊗ (+ 3 G.+√ + 1) ≡ (+ 1 G.+√ + 7)
gauss-product = refl

gauss-norm : G.norm (+ 1 G.+√ + 7) ≡ + 50
gauss-norm = refl

module P = Ring.QuadraticExtension +-*-commutativeRing (+ 2)

-- 3 + 2√2 has norm 9 − 8 = 1, so it is a unit with inverse 3 − 2√2.
pell-norm : P.norm (+ 3 P.+√ + 2) ≡ + 1
pell-norm = refl

pell-inverse : (+ 3 P.+√ + 2) P.⊗ P.conj (+ 3 P.+√ + 2) ≡ (+ 1 P.+√ + 0)
pell-inverse = refl

-- Its square 17 + 12√2 is the next solution of x² − 2y² = 1.
pell-square : (+ 3 P.+√ + 2) P.⊗ (+ 3 P.+√ + 2) ≡ (+ 17 P.+√ + 12)
pell-square = refl
