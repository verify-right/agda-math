{-# OPTIONS --safe --without-K #-}
-- One walk theorem, `power-walks` of Matrix.Walks, over two semirings, for the
-- graph 0 → 1, 0 → 2, 1 → 2, 2 → 2: over ℕ it counts walks, over Bool it tells
-- whether one exists. Algebra.MinPlus has the least weight of a walk.
-- `reach`: Floyd–Warshall on the same graph.
module Matrix.WalksExample where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Bool.Properties using (∨-zeroʳ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-semiring)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Matrix.Walks as Walks
import Matrix.EnrichedCategory as Enriched
open import Matrix.Preorder using (truth)
open import Matrix.Closure truth ∨-zeroʳ using (closure)

edge : Fin 3 → Fin 3 → Bool
edge 0F 1F = true
edge 0F 2F = true
edge 1F 2F = true
edge 2F 2F = true
edge _ _ = false

module Count = Walks +-*-semiring

count : Bool → ℕ
count true = 1
count false = 0

-- The walks 0 → 1 → 2 → 2 and 0 → 2 → 2 → 2.
walks-0-2 : (Count._^_ (λ i j → count (edge i j)) 3) 0F 2F ≡ 2
walks-0-2 = refl

module Reach = Enriched truth

no-walk-back : (edge Reach.^ 3) 2F 0F ≡ false
no-walk-back = refl

reach : closure edge 0F 2F ≡ true
reach = refl

no-return : closure edge 2F 0F ≡ false
no-return = refl
