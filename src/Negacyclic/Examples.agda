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
