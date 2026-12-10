{-# OPTIONS --safe --without-K #-}
-- Orbits of sizes 2 and 1 with values (1, 3 | 5), means (2 | 5) and
-- weights 1: Σ (p² − m²) = (1 − 4) + (9 − 4) + 0 = 2 = (1 − 2)² + (3 − 2)².
module Algebra.OrbitVarianceExample where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Counting.Blocks using (Block)
open import Algebra.OrbitVariance ZP.+-*-commutativeRing

size : Fin 2 → ℕ
size zero = 2
size (suc _) = 1

p : Block size → ℤ
p (zero , zero) = + 1
p (zero , suc _) = + 3
p (suc _ , _) = + 5

m w : Fin 2 → ℤ
m zero = + 2
m (suc _) = + 5
w _ = + 1

discrepancy : _ ≡ _
discrepancy = orbit-discrepancy size p m w (λ { zero → refl ; (suc zero) → refl })
