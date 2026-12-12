{-# OPTIONS --safe --without-K #-}
-- ⌊√99⌋ = 9 and ⌊∛1000⌋ = 10, each returned with its certificate r^k ≤ n < (r+1)^k.
module Arithmetic.IntegerRootExample where

open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.IntegerRoot

square-root : proj₁ (root 1 99) ≡ 9
square-root = refl

cube-root : proj₁ (root 2 1000) ≡ 10
cube-root = refl
