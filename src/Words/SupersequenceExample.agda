{-# OPTIONS --safe --without-K #-}
-- u = abcbdab, v = bdcaba (CLRS, §15.4): L(u, v) = 4, so a shortest
-- common supersequence has length 7 + 6 − 4 = 9.
module Words.SupersequenceExample where

open import Data.Char.Base using (Char)
open import Data.Char.Properties using (_≟_)
open import Data.List.Base using (List; length)
open import Data.String.Base using (toList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Words.IndelDistance _≟_ using (lcs)
open import Words.Supersequence _≟_

u v : List Char
u = toList "abcbdab"
v = toList "bdcaba"

common : lcs u v ≡ 4
common = refl

shortest : length (scs u v) ≡ 9
shortest = refl
