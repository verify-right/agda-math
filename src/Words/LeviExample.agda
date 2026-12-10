{-# OPTIONS --safe --without-K #-}
-- x = abab and y = ab commute; the computed common root is ab, with
-- x = (ab)² and y = (ab)¹.
module Words.LeviExample where

open import Data.Char.Base using (Char)
open import Data.List.Base using (List)
open import Data.Product.Base using (_,_; proj₁)
open import Data.String.Base using (toList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Words.Levi {A = Char}

x y : List Char
x = toList "abab"
y = toList "ab"

root : proj₁ (commute→powers x y refl) ≡ toList "ab"
root = refl
