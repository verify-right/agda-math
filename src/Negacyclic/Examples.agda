{-# OPTIONS --safe --without-K #-}
module Negacyclic.Examples where

open import Data.Integer.Base using (+_; -[1+_])
import Data.Integer.Properties as ℤ
open import Data.Vec.Base using ([]; _∷_)
open import Data.Fin.Base using (zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Vec.Base
import Data.Integer.Base
import Negacyclic.Matrix ℤ.+-*-commutativeRing (λ x → x) (λ x → refl) as M

example : M.apply (M.matrix (+ 1 ∷ + 2 ∷ + 0 ∷ + 0 ∷ []))
  (+ 1 ∷ + 0 ∷ + 0 ∷ + 1 ∷ []) zero ≡ -[1+ 0 ]
example = refl

import Negacyclic.Gram ℤ.+-*-commutativeRing (λ x → x) (λ x → refl) as G

gram-example : G.gram (+ 1 ∷ + 2 ∷ + 0 ∷ + 0 ∷ []) zero zero ≡ + 5
gram-example = refl

import Negacyclic.Faithful ℤ.+-*-commutativeRing (λ x → x) (λ x → refl) as F

first-column-example : M.matrix (+ 1 ∷ + 2 ∷ + 0 ∷ + 0 ∷ []) (suc zero) zero ≡ + 2
first-column-example = refl

first-column-certified : M.matrix (+ 1 ∷ + 2 ∷ + 0 ∷ + 0 ∷ []) (suc zero) zero ≡ + 2
first-column-certified = F.first-column (+ 1 ∷ + 2 ∷ + 0 ∷ + 0 ∷ []) (suc zero)

import Negacyclic.Involution ℤ.+-*-commutativeRing as I

conjugate-example : I.conjugate (+ 1 ∷ + 2 ∷ + 3 ∷ + 4 ∷ []) ≡
  (+ 1 ∷ -[1+ 3 ] ∷ -[1+ 2 ] ∷ -[1+ 1 ] ∷ [])
conjugate-example = refl

import Negacyclic.Entry ℤ.+-*-commutativeRing (λ x → x) (λ x → refl) as En

-- b = 1 + 2X + 3X² + 4X³ modulo X⁴ + 1. Row 0 of its matrix is
-- (1, -4, -3, -2); row 0 of the conjugate's matrix equals column 0.
b : Data.Vec.Base.Vec Data.Integer.Base.ℤ 4
b = + 1 ∷ + 2 ∷ + 3 ∷ + 4 ∷ []

row-zero₁ : M.matrix b zero (suc zero) ≡ -[1+ 3 ]
row-zero₁ = refl

row-zero₃ : M.matrix b zero (suc (suc (suc zero))) ≡ -[1+ 1 ]
row-zero₃ = refl

transpose-example : M.matrix (I.conjugate b) zero (suc zero) ≡ M.matrix b (suc zero) zero
transpose-example = refl

-- trace = 4 · 1.
trace-example : En.trace (M.matrix b) ≡ + 4
trace-example = refl
