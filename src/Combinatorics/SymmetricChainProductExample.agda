{-# OPTIONS --safe --without-K #-}
-- Words of length 3 over {0, 1, 2}: layer sizes 1, 3, 6, 7, 6, 3, 1.
-- The decomposition has 7 chains (the middle layer's size).
module Combinatorics.SymmetricChainProductExample where

open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (from-yes)
import Data.Nat.Properties as ℕP
open import Combinatorics.BoundedComposition using (C)
open import Combinatorics.SymmetricChainProduct 2

chain-count : SCD.k (scd 3) ≡ 7
chain-count = refl

rising : C 3 3 1 ≤ C 3 3 2
rising = unimodal 3 1 (from-yes (2 ℕP.<? 6))
