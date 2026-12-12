{-# OPTIONS --safe --without-K #-}
-- `NumberTheory.Kummer` for p = 2: adding 3 = 11₂ and 1 = 01₂ carries
-- twice, and C(4, 3) = 4 = 2². For p = 3: 4 + 5 = 11₃ + 12₃ carries at
-- both digits, and C(9, 4) = 126 = 2·3²·7.
module NumberTheory.KummerExample where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import NumberTheory.Kummer as K

_ : K.carries 0 4 3 1 0 ≡ 2
_ = refl

_ : K.carries 1 9 4 5 0 ≡ 2
_ = refl
