{-# OPTIONS --safe --without-K #-}
-- RM(1, 3) (the [8, 4, 4] extended Hamming code): dimension 1 + 3 = 4;
-- RM(2, 4): 1 + 4 + 6 = 11. A message and its codeword in RM(1, 3).
module Codes.ReedMullerDimensionExample where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.ReedMullerDimension using (dim; partial)
open import Codes.ReedMullerSize using (encode)

dims : dim 1 3 ∷ dim 2 4 ∷ partial 4 2 ∷ [] ≡ 4 ∷ 11 ∷ 11 ∷ []
dims = refl

codeword : encode 1 3 (true ∷ false ∷ true ∷ true ∷ [])
         ≡ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ []
codeword = refl
