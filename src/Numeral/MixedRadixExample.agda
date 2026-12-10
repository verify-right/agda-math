{-# OPTIONS --safe --without-K #-}
-- Seconds, minutes, hours with bases (60, 60, 24): 1 h 2 min 3 s is
-- 3 + 60 · (2 + 60 · 1) = 3723 seconds, and 3723 decodes back.
module Numeral.MixedRadixExample where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin using (#_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Numeral.MixedRadix

clock : List _
clock = 60 ∷ 60 ∷ 24 ∷ []

time : Digits clock
time = # 3 , # 2 , # 1 , tt

seconds : toℕ (encode clock time) ≡ 3723
seconds = refl

back : decode clock (# 3723) ≡ time
back = refl
