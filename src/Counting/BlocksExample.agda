{-# OPTIONS --safe --without-K #-}
-- Blocks of sizes 2, 0, 3: (2, 1) has rank 2 + 0 + 1 = 3, and rank 4 is
-- the last element of block 2.
module Counting.BlocksExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Counting.Blocks

sizes : Fin 3 → ℕ
sizes zero = 2
sizes (suc zero) = 0
sizes (suc (suc zero)) = 3

size : total sizes ≡ 5
size = refl

ranked : toℕ (rank sizes (suc (suc zero) , suc zero)) ≡ 3
ranked = refl

unranked : unrank sizes (suc (suc (suc (suc zero)))) ≡ (suc (suc zero) , suc (suc zero))
unranked = refl
