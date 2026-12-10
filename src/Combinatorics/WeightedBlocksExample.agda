{-# OPTIONS --safe --without-K #-}
-- Two one-bit blocks with values (1, 2) and (1, 3) by weight: tuples of
-- total weight 1 contribute 2·1 + 1·3 = 5 = [z¹](1 + 2z)(1 + 3z).
module Combinatorics.WeightedBlocksExample where

open import Data.Nat.Base using (ℕ; suc)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.WeightedBlocks ℕP.+-*-commutativeSemiring

bit : ℕ → Block
bit v = record { size = 2 ; wt = toℕ ; val = λ { zero → 1 ; (suc _) → v } }

five : tuples (bit 2 ∷ bit 3 ∷ []) 1 ≡ 5
five = refl

by-profile : tuples (bit 2 ∷ bit 3 ∷ []) 1 ≡ conv (profile (bit 2)) (tuples (bit 3 ∷ [])) 1
by-profile = convolution (bit 2) (bit 3 ∷ []) 1
