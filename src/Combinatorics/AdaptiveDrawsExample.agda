{-# OPTIONS --safe --without-K #-}
-- Fair coin draws; after an even number of earlier draws the sampler
-- rejects 0, after an odd number it rejects 1 (history-dependent). Every
-- step rejects with mass ½, so three rejections in a row have mass
-- mass ⅛ = (½)³ (`three`, the bound of `fail-bound` is attained) and the
-- first accepted output has total mass 7/8 (`accepted`; `conservation`).
module Combinatorics.AdaptiveDrawsExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; ½; 1ℚ; _/_; _≤_)
import Data.Rational.Base
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational using (semiring; ordered)

even : ℕ → Bool
even zero = true
even (suc n) with even n
... | true = false
... | false = true

P : List (Fin 2) → Fin 2 → ℚ
P _ _ = ½

rej : List (Fin 2) → Fin 2 → Bool
rej h 0F = even (length h)
rej h 1F with even (length h)
... | true = false
... | false = true

open import Combinatorics.AdaptiveDraws semiring ordered P rej

three : fail 3 [] ≡ + 1 / 8
three = refl

-- Accepted within three draws: 1 − ⅛.
accepted : law 3 [] 0F Data.Rational.Base.+ law 3 [] 1F ≡ + 7 / 8
accepted = refl
