{-# OPTIONS --safe --without-K #-}
-- c = 1100: clearing one of its two ones and setting one of its two zeros
-- gives C(2,1)·C(2,1) = 4 words, all of weight 2 at distance 2.
module Codes.ExchangeProfileExample where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Codes.ExchangeProfile

_ : profile (true ∷ true ∷ false ∷ false ∷ []) 1 1 ≡ 4
_ = refl

_ : profile (true ∷ true ∷ false ∷ false ∷ []) 2 1 ≡ 2
_ = refl
