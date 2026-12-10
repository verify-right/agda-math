{-# OPTIONS --safe --without-K #-}
-- Grid 1/100: ⌊1/3⌋₁₀₀ = 33/100 (`third`), with gap 1/300 ≤ 1/100.
module Rational.FloorRoundingExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (_/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Rational.FloorRounding 99 4 using (grid)

third : grid (+ 1 / 3) ≡ + 33 / 100
third = refl
