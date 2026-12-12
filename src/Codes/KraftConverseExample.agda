{-# OPTIONS --safe --without-K #-}
-- Lengths 2, 2, 1 (counts c₂ = 2, c₁ = 1, c₀ = 0): Kraft sum 1/4 + 1/4 + 1/2 = 1.
-- The construction pairs the two length-2 requests into one length-1
-- request, codes {1, 1} as {0, 1}, and splits 0 into 00, 01.
module Codes.KraftConverseExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Product.Base using (proj₁)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.KraftConverse

_ : proj₁ (kraft-converse 2 (2 ∷ 1 ∷ 0 ∷ []) (s≤s (s≤s (s≤s (s≤s z≤n)))))
    ≡ (false ∷ false ∷ []) ∷ (false ∷ true ∷ []) ∷ (true ∷ []) ∷ []
_ = refl
