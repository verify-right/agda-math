{-# OPTIONS --safe --without-K #-}
-- Decoding a word of VT₀(6) after each possible deletion, by `refl`.
module Deletion.VarshamovTenengoltsExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Deletion.VarshamovTenengolts

-- x = 101101 has weight 1 + 3 + 4 + 6 = 14 ≡ 0 (mod 7).
x : Word
x = true ∷ false ∷ true ∷ true ∷ false ∷ true ∷ []

weight-x : weight x ≡ 14
weight-x = refl

-- Deleting any one of the six positions and decoding returns x.
all-deletions : map (λ d → decode 0 (del d x)) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) ≡
  just x ∷ just x ∷ just x ∷ just x ∷ just x ∷ just x ∷ []
all-deletions = refl
