{-# OPTIONS --safe --without-K #-}
-- Elias codes of 9 = 1001₂, and decoding a concatenation, by `refl`.
module Prefix.EliasExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Prefix.SelfDelimiting
open import Prefix.Elias

pattern 1b = true
pattern 0b = false

nine : Pos
nine = 0b ∷ 0b ∷ 1b ∷ []

value-nine : value nine ≡ 9
value-nine = refl

-- γ(9) = 000 1 001.
gamma-nine : Code.encode gamma nine ≡ 0b ∷ 0b ∷ 0b ∷ 1b ∷ 0b ∷ 0b ∷ 1b ∷ []
gamma-nine = refl

-- δ(9) = γ(4) 001 = 00100 001.
delta-nine : Code.encode delta nine ≡ 0b ∷ 0b ∷ 1b ∷ 0b ∷ 0b ∷ 0b ∷ 0b ∷ 1b ∷ []
delta-nine = refl

-- The δ codes of 9, 1 and 2 concatenated decode back to the triple.
triple : decode-all delta 3 (encode-all delta (nine ∷ [] ∷ (0b ∷ []) ∷ [])) ≡ just (nine ∷ [] ∷ (0b ∷ []) ∷ [] , [])
triple = refl
