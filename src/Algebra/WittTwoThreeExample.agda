{-# OPTIONS --safe --without-K #-}

-- Over 𝔽₃, W₂ is ℤ/9: 1 + 1 + 1 = (0, 1), i.e. 3.
module Algebra.WittTwoThreeExample where

open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Modular.Ring 1 using (commutativeRing)
open import Algebra.WittTwoThree commutativeRing

one-one-one : (⟨ 1 , 0 ⟩ ⊕ ⟨ 1 , 0 ⟩ ⊕ ⟨ 1 , 0 ⟩) ≋ ⟨ 0 , 1 ⟩
one-one-one = refl , refl
