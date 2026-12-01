{-# OPTIONS --safe --without-K #-}
module Negacyclic.Examples where

open import Data.Integer.Base using (+_; -[1+_])
import Data.Integer.Properties as ℤ
open import Data.Vec.Base using ([]; _∷_)
open import Data.Fin.Base using (zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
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
