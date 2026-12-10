{-# OPTIONS --safe --without-K #-}
-- Radices (2, 3, 4): six words have digit sum 3, and the sums 0 and 1
-- together have 1 + 3 = 4 words.
module Combinatorics.MixedCompositionExample where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_; [])
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Counting.Blocks using (total)
open import Combinatorics.MixedComposition

six : C (2 ∷ 3 ∷ 4 ∷ []) 3 ≡ 6
six = refl

sums : Fin 2 → ℕ
sums zero = 0
sums (suc _) = 1

four : total (λ i → C (2 ∷ 3 ∷ 4 ∷ []) (sums i)) ≡ 4
four = refl

-- (1, 0, 2) round-trips through its rank.
word : Layer (2 ∷ 3 ∷ 4 ∷ []) 3
word = (suc zero , zero , suc (suc zero) , tt) , refl

round-trip : Inverse.from (layer _ _) (Inverse.to (layer (2 ∷ 3 ∷ 4 ∷ []) 3) word) ≡ word
round-trip = refl
