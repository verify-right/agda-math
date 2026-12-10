{-# OPTIONS --safe --without-K #-}
-- fusc 0 … 16 = 0 1 1 2 1 3 2 3 1 4 3 5 2 5 3 4 1. The coprime pair (3, 5)
-- sits at position 11 = 1011₂, path true ∷ true ∷ false (least significant
-- bit first, leading 1 implicit): fusc 11 = 3, fusc 12 = 5.
module Rational.SternDiatomicExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; map; upTo)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Rational.CalkinWilf using (node)
open import Rational.SternDiatomic

sequence : map fusc (upTo 17) ≡ 0 ∷ 1 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ 2 ∷ 3 ∷ 1 ∷ 4 ∷ 3 ∷ 5 ∷ 2 ∷ 5 ∷ 3 ∷ 4 ∷ 1 ∷ []
sequence = refl

position : value (true ∷ true ∷ false ∷ []) ≡ 11
position = refl

pair : node (true ∷ true ∷ false ∷ []) ≡ (fusc 11 , fusc 12)
pair = refl
