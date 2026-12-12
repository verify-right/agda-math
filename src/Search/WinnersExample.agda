{-# OPTIONS --safe --without-K #-}
-- Pairs (a, b) scored by min(a, b): among (1,3), (2,2), (3,1), (2,3), (3,2)
-- the maximum score 2 is attained three times, and `winners` returns all
-- three ties in list order.
module Search.WinnersExample where

open import Data.Nat.Base using (ℕ; _≤_; _⊓_)
open import Data.Nat.Properties using (_≤?_; ≤-trans; ≤-total)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Search.Winners

score : ℕ × ℕ → ℕ
score (a , b) = a ⊓ b

_≼_ : ℕ × ℕ → ℕ × ℕ → Set
x ≼ y = score x ≤ score y

candidates : List (ℕ × ℕ)
candidates = (1 , 3) ∷ (2 , 2) ∷ (3 , 1) ∷ (2 , 3) ∷ (3 , 2) ∷ []

ties : winners _≼_ (λ x y → score x ≤? score y) ≤-trans (λ x y → ≤-total (score x) (score y)) candidates
     ≡ (2 , 2) ∷ (2 , 3) ∷ (3 , 2) ∷ []
ties = refl
