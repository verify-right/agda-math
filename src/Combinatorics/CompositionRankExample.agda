{-# OPTIONS --safe --without-K #-}
-- Radices (3, 2, 4), digit sum 3: the word (1, 1, 1) has rank 3 and is
-- recovered by the fast unrank (`small-rank`, `small-unrank`).
-- The XMSS/LeanSig parameters C(4, 64, 133) are tested in compiled code
-- (`Combinatorics.CompositionRankMain`).
module Combinatorics.CompositionRankExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Patterns using (0F; 1F; 3F)
open import Data.List.Base using (List; []; _∷_; replicate)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.CompositionRank 133

small-rank : rankℕ (rows (3 ∷ 2 ∷ 4 ∷ [])) (1F , 1F , 1F , tt) 3 ≡ 3
small-rank = refl

small-unrank : unrankℕ (rows (3 ∷ 2 ∷ 4 ∷ [])) 3 3 ≡ just (1F , 1F , 1F , tt)
small-unrank = refl
