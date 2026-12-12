{-# OPTIONS --safe --without-K #-}
-- Injections Fin 2 → Fin 4: 4·3 = 12, by enumeration and by the theorem.
module Counting.InjectionsExample where

open import Data.Bool.Properties using (T?)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Counting.Finite using (count; vectors)
open import Counting.Injections

enumerated : count (vectors 4 2) (λ w → T? (distinct w)) ≡ 12
enumerated = refl

by-theorem : count (vectors 4 2) (λ w → T? (distinct w)) ≡ falling 4 2
by-theorem = injections 4 2
