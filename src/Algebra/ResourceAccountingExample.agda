{-# OPTIONS --safe --without-K #-}
-- Budget 10 with allocations 6 and 4 and nothing consumed. Spend 2 of the
-- first (6 = 2 + 4), then delegate the second allocation 4 to children 1
-- and 2. The final state consumes 2 with allocations 4, 1, 2: mass 9 ≤ 10.
module Algebra.ResourceAccountingExample where

open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; _◅_) renaming (ε to done)
open import Algebra.ResourceAccounting
open Accounting ℕ-ordered

start finish : State
start = ⟨ 0 , 6 ∷ 4 ∷ [] ⟩
finish = ⟨ 2 , 4 ∷ 1 ∷ 2 ∷ [] ⟩

run : Star Step start finish
run = spend 0 [] (4 ∷ []) 2 4 ◅ delegate 2 (4 ∷ []) [] 4 (1 ∷ 2 ∷ []) (s≤s (s≤s (s≤s z≤n))) ◅ done

within-budget : mass finish ≤ 10
within-budget = invariant run ≤-refl
