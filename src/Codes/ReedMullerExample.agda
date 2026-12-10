{-# OPTIONS --safe --without-K #-}
-- A codeword of RM(1, 3), the [8, 4, 4] extended Hamming code, built by
-- three Plotkin steps; its weight 4 meets the bound 2^(3 − 1).
module Codes.ReedMullerExample where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (_≤_; _^_; _∸_; s≤s; z≤n)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.ReedMuller

-- RM(1, 1) ∋ (1 | 1 ⊕ 1) = 10.
c₁ = plotkin {r = 0} {m = 0} (full (true ∷ [])) repetition-ones
-- RM(1, 2) ∋ (10 | 10 ⊕ 11) = 1001.
c₂ = plotkin {r = 0} {m = 1} c₁ repetition-ones
-- RM(1, 3) ∋ (1001 | 1001 ⊕ 0000) = 10011001.
c₃ = plotkin {r = 0} {m = 2} c₂ repetition-zero

word : RM 1 3 (true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ false ∷ true ∷ [])
word = c₃

weight-four : weight (true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ false ∷ true ∷ []) ≡ 4
weight-four = refl

bound : 2 ^ (3 ∸ 1) ≤ 4
bound = minimum-weight word (s≤s z≤n)
