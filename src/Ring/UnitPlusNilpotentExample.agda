{-# OPTIONS --safe --without-K #-}

-- In ℤ/8: 3 · 3 = 9 ≡ 1 and 4² ≡ 0, so 3 + 4 = 7 is a unit.
module Ring.UnitPlusNilpotentExample where

open import Relation.Binary.PropositionalEquality using (refl)
open import Modular.Ring 6 using (commutativeRing)
open import Ring.UnitPlusNilpotent commutativeRing

seven-unit = unit-plus-nilpotent {u = 3} {v = 3} {n = 4} refl (2 , refl)
  where open import Data.Product.Base using (_,_)
