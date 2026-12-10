{-# OPTIONS --safe --without-K #-}
-- The 3-fold repetition code with majority decoding corrects one error,
-- so `decoder-distance` gives distance > 2 between 000 and 111. The
-- midpoint one step from 000 towards 111 is 100.
module Codes.DecodingRadiusExample where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_)
open import Data.Nat.Base using (_≤_; _<_; s≤s; z≤n)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.Plotkin using (Word; dist)
open import Codes.DecodingRadius

enc : Bool → Word 3
enc b = b ∷ b ∷ b ∷ []

majority : Word 3 → Bool
majority (a ∷ b ∷ c ∷ []) = (a ∧ b) ∨ (b ∧ c) ∨ (a ∧ c)

corrects : ∀ m y → dist (enc m) y ≤ 1 → majority y ≡ m
corrects false (false ∷ false ∷ false ∷ []) _ = refl
corrects false (false ∷ false ∷ true ∷ []) _ = refl
corrects false (false ∷ true ∷ false ∷ []) _ = refl
corrects false (false ∷ true ∷ true ∷ []) (s≤s ())
corrects false (true ∷ false ∷ false ∷ []) _ = refl
corrects false (true ∷ false ∷ true ∷ []) (s≤s ())
corrects false (true ∷ true ∷ false ∷ []) (s≤s ())
corrects false (true ∷ true ∷ true ∷ []) (s≤s ())
corrects true (false ∷ false ∷ false ∷ []) (s≤s ())
corrects true (false ∷ false ∷ true ∷ []) (s≤s ())
corrects true (false ∷ true ∷ false ∷ []) (s≤s ())
corrects true (false ∷ true ∷ true ∷ []) _ = refl
corrects true (true ∷ false ∷ false ∷ []) (s≤s ())
corrects true (true ∷ false ∷ true ∷ []) _ = refl
corrects true (true ∷ true ∷ false ∷ []) _ = refl
corrects true (true ∷ true ∷ true ∷ []) _ = refl

midpoint : mid 1 (enc false) (enc true) ≡ true ∷ false ∷ false ∷ []
midpoint = refl

separated : 2 < dist (enc false) (enc true)
separated = decoder-distance 1 enc majority corrects false true (λ ())
