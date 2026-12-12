{-# OPTIONS --safe --without-K #-}

-- Over 𝔽₂ (ℤ/2), W₂ is ℤ/4 written in binary Teichmüller digits:
-- 1 + 1 = (0, 1), i.e. 2, and (0, 1) + (0, 1) = (0, 0), i.e. 4 = 0.
module Algebra.WittTwoTwoExample where

open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Modular.Ring 0 using (commutativeRing)
open import Algebra.WittTwoTwo commutativeRing

one-plus-one : (⟨ 1 , 0 ⟩ ⊕ ⟨ 1 , 0 ⟩) ≋ ⟨ 0 , 1 ⟩
one-plus-one = refl , refl

two-plus-two : (⟨ 0 , 1 ⟩ ⊕ ⟨ 0 , 1 ⟩) ≋ ⟨ 0 , 0 ⟩
two-plus-two = refl , refl

-- In W₂(𝔽₂) = ℤ/4, doubling 1 = (1, 0) gives V(F(1)) = (0, 1) = 2.
open CharTwo refl using (double)

double-one = double ⟨ 1 , 0 ⟩
