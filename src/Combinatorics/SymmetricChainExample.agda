{-# OPTIONS --safe --without-K #-}
-- The 3 × 4 grid splits into chains of lengths 6, 4, 2 (12 elements).
-- (1, 2) lies in chain 1 = (0,1), (1,1), (1,2), (1,3) at position 2;
-- its rank 1 + 2 equals chain index + position.
module Combinatorics.SymmetricChainExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Counting.Blocks using (total)
open import Combinatorics.SymmetricChain

lengths : total (len 3 4) ≡ 12
lengths = refl

element : Inverse.to (chains 3 4) (suc zero , suc (suc zero)) ≡ (suc zero , suc (suc zero))
element = refl

-- Chain 2 is (0,2), (0,3).
back : Inverse.from (chains 3 4) (suc (suc zero) , suc zero) ≡ (zero , suc (suc (suc zero)))
back = refl

-- {(0,1), (1,0)} is an antichain in the 2 × 3 grid; the bound gives 2 ≤ min(2, 3).
open import Data.Nat.Base using (_≤_; _⊓_)
open import Data.Product.Base using (_×_)
open import Data.Fin.Base using (toℕ)

pair : Fin 2 → Fin 2 × Fin 3
pair zero = zero , suc zero
pair (suc zero) = suc zero , zero

pair-antichain : Antichain pair
pair-antichain zero zero _ = refl
pair-antichain zero (suc zero) (_ , ())
pair-antichain (suc zero) zero (() , _)
pair-antichain (suc zero) (suc zero) _ = refl

bounded : 2 ≤ 2 ⊓ 3
bounded = antichain-bound 2 3 pair pair-antichain
