{-# OPTIONS --safe --without-K #-}
-- x = 1101: weight 1 + 2 + 4 = 7; its complement 0010 has weight 3;
-- 7 + 3 = 10 = 4 · 5 / 2.
module Deletion.VTComplementExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Deletion.VarshamovTenengolts using (weight)
open import Deletion.VTComplement

x-weight : weight (true ∷ true ∷ false ∷ true ∷ []) ≡ 7
x-weight = refl

x̄-weight : weight (complement (true ∷ true ∷ false ∷ true ∷ [])) ≡ 3
x̄-weight = refl
