{-# OPTIONS --safe --without-K #-}
-- Indel distances from the source's examples, over ℕ.
module Words.IndelDistanceExample where

open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Words.IndelDistance _≟_

swap : indel (0 ∷ 1 ∷ []) (1 ∷ 0 ∷ []) ≡ 2
swap = refl

shift : indel (0 ∷ 1 ∷ 2 ∷ []) (2 ∷ 3 ∷ 4 ∷ []) ≡ 4
shift = refl

common : lcs (1 ∷ 3 ∷ 4 ∷ 1 ∷ 2 ∷ []) (3 ∷ 4 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ []) ≡ 4
common = refl

open import Data.Product.Base using (proj₁)

longest : proj₁ (witness (1 ∷ 3 ∷ 4 ∷ 1 ∷ 2 ∷ []) (3 ∷ 4 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ [])) ≡ 3 ∷ 4 ∷ 1 ∷ 2 ∷ []
longest = refl
