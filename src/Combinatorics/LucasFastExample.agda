{-# OPTIONS --safe --without-K #-}

-- F₉₀ by fast doubling over ℤ (7 binary digits).
module Combinatorics.LucasFastExample where

open import Data.Integer.Base using (+_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Binary.Base using (fromℕ)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.LucasFast +-*-commutativeRing (+ 1) (+ 1)

f90 : proj₁ (fast (fromℕ 90)) ≡ + 2880067194370816120
f90 = refl
