{-# OPTIONS --safe --without-K #-}
-- Ball volumes, and the repetition code {000, 111} (d = 3, t = 1), which
-- is perfect: 2 · vol 3 1 = 2 · 4 = 2³.
module Codes.HammingBoundExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base using (_≤_; _<_; z≤n; s≤s; _*_; _^_)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.Plotkin using (Word; Far)
open import Codes.HammingBound

-- vol 7 1 = 8 and vol 7 3 = 1 + 7 + 21 + 35 = 64.
volumes : vol 7 1 * vol 7 3 ≡ 512
volumes = refl

repetition : List (Word 3)
repetition = (false ∷ false ∷ false ∷ []) ∷ (true ∷ true ∷ true ∷ []) ∷ []

far : AllPairs (Far 3) repetition
far = (s≤s (s≤s (s≤s z≤n)) ∷ []) ∷ [] ∷ []

bound : length repetition * vol 3 1 ≤ 2 ^ 3
bound = hamming-bound {t = 1} far (s≤s (s≤s (s≤s z≤n)))

perfect : length repetition * vol 3 1 ≡ 2 ^ 3
perfect = refl
