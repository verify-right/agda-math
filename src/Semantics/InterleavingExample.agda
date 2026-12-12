{-# OPTIONS --safe --without-K #-}

-- Deposits into an account commute, so two interleavings of the same
-- deposits give the same balance.
module Semantics.InterleavingExample where

open import Data.List.Base using (_∷_; [])
open import Data.List.Relation.Binary.Permutation.Propositional using (swap; prep; refl)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_)

deposit : ℕ → ℕ → ℕ
deposit d balance = d + balance

open import Semantics.Interleaving deposit

commute : ∀ x y z → x + (y + z) ≡ y + (x + z)
commute = solve-∀

same-balance : ∀ b → run (5 ∷ 3 ∷ 7 ∷ []) b ≡ run (3 ∷ 5 ∷ 7 ∷ []) b
same-balance = permutation-invariant commute (swap {xs = 7 ∷ []} {ys = 7 ∷ []} 5 3 refl)
