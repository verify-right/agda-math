{-# OPTIONS --safe --without-K #-}
-- k = 3: step maps 0, 1, 2, 3, 4, 5 to 1, 2, 4, 5, 7, 8, the numbers
-- not divisible by 3.
module Josephus.BackwardStepExample where

open import Data.List.Base using (List; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Josephus.BackwardStep 1

orbit : map step (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) ≡ 1 ∷ 2 ∷ 4 ∷ 5 ∷ 7 ∷ 8 ∷ []
orbit = refl

back : map unstep (1 ∷ 2 ∷ 4 ∷ 5 ∷ 7 ∷ 8 ∷ []) ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []
back = refl
