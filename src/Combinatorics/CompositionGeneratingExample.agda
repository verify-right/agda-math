{-# OPTIONS --safe --without-K #-}
-- C(4, 3, 3) = 10 = [z³](1 + z + z² + z³)³.
module Combinatorics.CompositionGeneratingExample where

open import Data.List.Base using (replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.BoundedComposition using (C)
import Data.Nat.Properties as ℕP
open import Combinatorics.WeightedBlocks ℕP.+-*-commutativeSemiring using (tuples)
open import Combinatorics.CompositionGenerating

ten : tuples (replicate 3 (digit 4)) 3 ≡ 10
ten = refl

same : C 4 3 3 ≡ tuples (replicate 3 (digit 4)) 3
same = layers 4 3 3
