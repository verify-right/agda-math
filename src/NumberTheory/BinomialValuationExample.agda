{-# OPTIONS --safe --without-K #-}
-- p = 2, m = n = 2: v₂(C(4, 2)) = v₂(6) = 1 and 1 + (L(2) + L(2)) = 1 + 2 = 3 = L(4).
module NumberTheory.BinomialValuationExample where

open import Data.Nat.Base using (_+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.SubsetRank using (C)
open import NumberTheory.Legendre 0 using (legendre)
open import NumberTheory.Valuation 0 using (valuation)
open import NumberTheory.BinomialValuation 0 using (C-nonzero)

_ : valuation (C 4 2) {{C-nonzero 2 2}} ≡ 1
_ = refl

_ : legendre 4 ≡ 3
_ = refl
