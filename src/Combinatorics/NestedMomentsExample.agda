{-# OPTIONS --safe --without-K #-}
-- a = (1, 1, 1), b = (1, 0, 0): u = 3, v = 1. Disjoint (I, K) with
-- |I| = |K| = 1, a on I, b on K: K = {0}, I ∈ {{1}, {2}}, so 2 pairs,
-- = C(1, 1)·C(2, 1) (`two`).
module Combinatorics.NestedMomentsExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.NestedMoments
import Data.Nat.Base

a b : Fin 3 → Bool
a _ = true
b 0F = true
b _ = false

two : mixed a b 1 1 ≡ 2
two = refl

closed : mixed a b 1 1 ≡ 1 Data.Nat.Base.* 2
closed = nested a b (λ _ _ → refl) 1 1
