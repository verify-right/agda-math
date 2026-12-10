{-# OPTIONS --safe --without-K #-}
-- n = 12, h = 8: d = gcd(12, 8) = 4 orbits of length m = 3.
-- (a, j) = (1, 2) gives 1 + 2·8 = 17 ≡ 5 (mod 12); the inverse recovers it.
module NumberTheory.CyclicOrbitsExample where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.CyclicOrbits 12 8 {{_}}

four-orbits : d ≡ 4
four-orbits = refl

length-three : m ≡ 3
length-three = refl

five : toℕ (Inverse.to orbits (suc zero , suc (suc zero))) ≡ 5
five = refl

back : Inverse.from orbits (Inverse.to orbits (suc zero , suc (suc zero))) ≡ (suc zero , suc (suc zero))
back = Inverse.strictlyInverseʳ orbits _
