{-# OPTIONS --safe --without-K #-}

-- Over ℤ: the commutator of x = (1, 0, 0) and y = (0, 1, 0) is the
-- central element (0, 0, 1).
module Group.HeisenbergExample where

open import Data.Integer.Base using (+_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Group.Heisenberg +-*-commutativeRing

x y : H
x = ⟨ + 1 , + 0 , + 0 ⟩
y = ⟨ + 0 , + 1 , + 0 ⟩

commutator-value : x · y · inv x · inv y ≡ ⟨ + 0 , + 0 , + 1 ⟩
commutator-value = refl
