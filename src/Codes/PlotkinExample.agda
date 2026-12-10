{-# OPTIONS --safe --without-K #-}
-- The [3, 2, 2] even-weight code {000, 110, 101, 011} meets the Plotkin
-- bound: n = 3, d = 2, M = 4 and M (2d − n) = 4 = 2d.
module Codes.PlotkinExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base using (_≤_; z≤n; s≤s; _*_; _∸_)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.Plotkin

even : List (Word 3)
even = (false ∷ false ∷ false ∷ []) ∷ (true ∷ true ∷ false ∷ []) ∷ (true ∷ false ∷ true ∷ []) ∷ (false ∷ true ∷ true ∷ []) ∷ []

two : 2 ≤ 2
two = s≤s (s≤s z≤n)

far : AllPairs (Far 2) even
far = (two ∷ two ∷ two ∷ []) ∷ (two ∷ two ∷ []) ∷ (two ∷ []) ∷ [] ∷ []

tight : length even * (2 * 2 ∸ 3) ≡ 2 * 2
tight = refl

bound : length even * (2 * 2 ∸ 3) ≤ 2 * 2
bound = plotkin-size far

total : pairs even ≡ 24
total = refl
