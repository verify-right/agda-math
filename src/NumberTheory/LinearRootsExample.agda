{-# OPTIONS --safe --without-K #-}
-- 6x ≡ 0 (mod 15) has gcd(6, 15) = 3 solutions: x = 0, 5, 10.
module NumberTheory.LinearRootsExample where

open import Data.Nat.Divisibility using (_∣?_)
open import Data.Nat.Base using (_*_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.KernelCount using (count)
open import NumberTheory.LinearRoots

three : count 15 (λ x → does (15 ∣? 6 * x)) ≡ 3
three = roots-count 15 6
