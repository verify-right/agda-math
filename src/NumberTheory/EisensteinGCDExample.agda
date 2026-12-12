{-# OPTIONS --safe --without-K #-}

-- gcd(3, 2 + ω) has norm 3: 3 = (2 + ω)(1 − ω), so 2 + ω divides 3.
module NumberTheory.EisensteinGCDExample where

open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.EisensteinDivision using (module E)
open E using (_+ω_)
open import NumberTheory.EisensteinGCD

gcd-norm : size (GCD.g (gcd (+ 3 +ω + 0) (+ 2 +ω + 1))) ≡ 3
gcd-norm = refl
