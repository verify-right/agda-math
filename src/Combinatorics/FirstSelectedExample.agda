{-# OPTIONS --safe --without-K #-}
-- Three blocks with weights V = 1, W = 2, L = 3 and first selected index
-- below k = 2. Patterns with two selected blocks: {0, 1}, {0, 2}, {1, 2},
-- each of weight 2·3 = 6, so D 3 2 = 18 (`value`), and the recurrence
-- equals the pattern sum (`agrees`).
module Combinatorics.FirstSelectedExample where

open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.FirstSelected ℕP.+-*-commutativeSemiring (λ _ → 1) (λ _ → 2) (λ _ → 3) 2

value : D 3 2 ≡ 18
value = refl

agrees : D 3 2 ≡ P 3 2
agrees = recurrence 3 2

-- No pattern with zero selected blocks survives past k.
none : D 3 0 ≡ 0
none = refl
