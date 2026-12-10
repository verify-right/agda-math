{-# OPTIONS --safe --without-K #-}
-- Greedy codes computed by `Codes.GilbertVarshamov.code`.
module Codes.GilbertVarshamovExample where

open import Data.List.Base using (length)
open import Data.Nat.Base using (_*_; _^_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.HammingBound using (vol)
open import Codes.GilbertVarshamov

-- Length 7, distance 3: the greedy code has 16 words. Gilbert–Varshamov
-- only promises 2⁷ / vol 7 2 = 128 / 29, that is, at least 5 words; 16
-- meets the Hamming bound 16 · vol 7 1 = 2⁷, so the code is perfect.
size : length (code 2 {7}) ≡ 16
size = refl

perfect : length (code 2 {7}) * vol 7 1 ≡ 2 ^ 7
perfect = refl
