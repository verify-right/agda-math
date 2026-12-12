{-# OPTIONS --safe --without-K #-}

-- Summing [1 … 5] tail-recursively gives the same 15 as the right fold.
module Semantics.AccumulatorExample where

open import Data.List.Base using (_∷_; []; foldl)
open import Data.Nat.Base using (_+_)
open import Data.Nat.Properties using (+-0-monoid)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Semantics.Accumulator +-0-monoid

sum-agrees : foldl _+_ 0 (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) ≡ fold (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ [])
sum-agrees = tail-recursive (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ [])
