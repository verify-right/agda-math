{-# OPTIONS --safe --without-K #-}
-- The 3-bit Gray cycle 000, 001, 011, 010, 110, 111, 101, 100 (written
-- most significant bit first; vectors below are least significant first).
module Bits.GrayCodeExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Bits.GrayCode

pattern 1b = true
pattern 0b = false

counter : List (Bits 3)
counter = (0b ∷ 0b ∷ 0b ∷ []) ∷ (1b ∷ 0b ∷ 0b ∷ []) ∷ (0b ∷ 1b ∷ 0b ∷ []) ∷ (1b ∷ 1b ∷ 0b ∷ [])
        ∷ (0b ∷ 0b ∷ 1b ∷ []) ∷ (1b ∷ 0b ∷ 1b ∷ []) ∷ (0b ∷ 1b ∷ 1b ∷ []) ∷ (1b ∷ 1b ∷ 1b ∷ []) ∷ []

cycle : map gray counter ≡
    (0b ∷ 0b ∷ 0b ∷ []) ∷ (1b ∷ 0b ∷ 0b ∷ []) ∷ (1b ∷ 1b ∷ 0b ∷ []) ∷ (0b ∷ 1b ∷ 0b ∷ [])
  ∷ (0b ∷ 1b ∷ 1b ∷ []) ∷ (1b ∷ 1b ∷ 1b ∷ []) ∷ (1b ∷ 0b ∷ 1b ∷ []) ∷ (0b ∷ 0b ∷ 1b ∷ []) ∷ []
cycle = refl

decoded : map (λ x → ungray (gray x)) counter ≡ counter
decoded = refl
