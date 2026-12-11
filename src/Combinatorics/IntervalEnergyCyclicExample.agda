{-# OPTIONS --safe --without-K #-}
-- ℤ/7 and S = {0, 1, 2, 3} (2·3 < 7): E = 44 = (2·64 + 4)/3, computed
-- directly from the cyclic definition (`direct`) and from the theorem
-- (`closed`).
module Combinatorics.IntervalEnergyCyclicExample where

open import Data.Nat.Base using (s≤s; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.IntervalEnergyCyclic 4 4

direct : cyclic-energy ≡ 44
direct = refl

closed = cyclic-closed (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
