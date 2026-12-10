{-# OPTIONS --safe --without-K #-}
-- 72 = 2³·9, so v₂(72) = 3. With p = 3: v₃(18) = v₃(45) = 2 and
-- v₃(18·45) = v₃(810) = 4.
module NumberTheory.ValuationExample where

open import Data.Nat.Base using (_*_; _+_)
open import Data.Nat.Primality using (prime?)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import NumberTheory.Valuation as V

module Two = V 0
module Three = V 1

seventy-two : Two.exponent (Two.factorize 72) ≡ 3 × Two.unit (Two.factorize 72) ≡ 9
seventy-two = refl , refl

product : Three.valuation (18 * 45) ≡ Three.valuation 18 + Three.valuation 45
product = Three.valuation-mul (from-yes (prime? 3)) 18 45

value : Three.valuation 810 ≡ 4
value = refl
