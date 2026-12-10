{-# OPTIONS --safe --without-K #-}
-- p = 3, n = 10: L(10) = 3 + 1 = 4 and 10! = 3628800 = 3⁴ · 44800, with
-- 3 ∤ 44800. U(10) = 1·2·4·5·7·8·10 = 22400 collects the non-multiples.
module NumberTheory.LegendreExactExample where

open import Data.Nat.Base using (_!)
open import Data.Nat.Properties using (_!≢0)
open import Data.Nat.Primality using (prime?)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.Legendre 1 using (legendre)
open import NumberTheory.Valuation 1
open import NumberTheory.LegendreExact 1

computed : legendre 10 ≡ 4 × valuation (10 !) {{10 !≢0}} ≡ 4 × U 10 ≡ 22400
computed = refl , refl , refl

certificate : unit (proj₁ (factorial-factorization (from-yes (prime? 3)) 10)) ≡ 44800
certificate = refl

exact : valuation (10 !) {{10 !≢0}} ≡ legendre 10
exact = legendre-exact (from-yes (prime? 3)) 10
