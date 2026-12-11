{-# OPTIONS --safe --without-K #-}
-- n = 7, w = 3, one shift, t = 2: B = 7·4·T(1,2)·q₃ = 56/35 = 8/5 (c = 2
-- needs q₄ = 0) (`small`). Loose, as the note warns.
module Rational.ForestBoundExample where

open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (_/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Rational.ForestBound 7 3 (s≤s (s≤s (s≤s z≤n)))

small : forest-bound 1 2 ≡ + 8 / 5
small = refl
