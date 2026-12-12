{-# OPTIONS --safe --without-K #-}

-- (7 + 2ω) / (2 + ω): N(2 + ω) = 3 and (7 + 2ω)(1 − ω) = 9 − 3ω, so the
-- quotient is 3 − ω and the remainder 0.
module NumberTheory.EisensteinDivisionExample where

open import Data.Integer.Base using (+_; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.EisensteinDivision
open E using (_+ω_)

open Division (+ 7 +ω + 2) (+ 2 +ω + 1) 2 refl

quotient-value : quotient ≡ (+ 3 +ω - + 1)
quotient-value = refl

remainder-value : remainder ≡ (+ 0 +ω + 0)
remainder-value = refl
