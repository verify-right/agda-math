{-# OPTIONS --safe --without-K #-}
-- Words of length 3 over {0, 1, 2}: layer sizes 1, 3, 6, 7, 6, 3, 1.
-- The decomposition has 7 chains (the middle layer's size).
module Combinatorics.SymmetricChainProductExample where

open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (from-yes)
import Data.Nat.Properties as ℕP
open import Combinatorics.BoundedComposition using (C; layer)
open import Data.Product.Base using (proj₁)
open import Function.Bundles using (Inverse)
open import Combinatorics.SymmetricChainProduct 2


rising : C 3 3 1 ≤ C 3 3 2
rising = unimodal 3 1 (from-yes (2 ℕP.<? 6))

-- Every antichain has at most C(3, 3, 3) = 7 words; `layer-antichain` shows
-- the middle layer attains this.
module A = Antichains 3
module M = A.Middle 3 (from-yes (6 ℕP.≤? 6)) (from-yes (6 ℕP.≤? 7))

middle-size : C 3 3 3 ≡ 7
middle-size = refl

bound : ∀ {a} e → Antichain {a} e → a ≤ C 3 3 3
bound = M.maximum

