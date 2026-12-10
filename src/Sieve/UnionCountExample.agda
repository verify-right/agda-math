{-# OPTIONS --safe --without-K #-}
-- k = 3, U = {1, 3}: the 9 = 3² pairs are counted by evaluation and by
-- `union-count`; U = ∅ has only the pair (∅, ∅).
module Sieve.UnionCountExample where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sieve.UnionCount

nine : pairs (true ∷ false ∷ true ∷ []) ≡ 9
nine = refl

nine′ : pairs (true ∷ false ∷ true ∷ []) ≡ 9
nine′ = union-count (true ∷ false ∷ true ∷ [])

one : pairs (false ∷ false ∷ false ∷ []) ≡ 1
one = refl
