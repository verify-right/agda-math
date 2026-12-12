{-# OPTIONS --safe --without-K #-}

-- 4-bit words: 9 + 12 = 21 = 5 + 16, so the sum word is 5 and the
-- carry-out (overflow) is set.
module Bits.RippleCarryExample where

open import Data.Bool.Base using (true; false)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Bits.RippleCarry

nine twelve : _
nine   = true ∷ false ∷ false ∷ true ∷ []
twelve = false ∷ false ∷ true ∷ true ∷ []

sum : add nine twelve false ≡ ((true ∷ false ∷ true ∷ false ∷ []) , true)
sum = refl
