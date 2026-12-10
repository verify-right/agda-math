{-# OPTIONS --safe --without-K #-}
-- ℤ/7: −1 is represented by 6, and 3·5 ≡ 1.
module Integer.ModularExample where

open import Data.Integer.Base using (+_; -_; _*_)
open import Data.Fin.Base using (toℕ)
open import Data.Integer.Divisibility.Signed using (divides)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Integer.Modular 7

minus-one : toℕ (encode (- + 1)) ≡ 6
minus-one = refl

inverse : + 3 * + 5 ≈ + 1
inverse = mod (divides (+ 2) refl)

same-class : encode (+ 3 * + 5) ≡ encode (+ 1)
same-class = encode-cong inverse
