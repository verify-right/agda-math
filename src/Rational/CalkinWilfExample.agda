{-# OPTIONS --safe --without-K #-}
-- 3/5 sits at path (3,5) → (3,2) → (1,2) → (1,1), so its bit string
-- (last step first) is false ∷ true ∷ false ∷ [].
module Rational.CalkinWilfExample where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Nat.Coprimality using (coprime?)
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Rational.CalkinWilf

three-five : path 3 5 (s≤s z≤n) (s≤s z≤n) (toWitness {a? = coprime? 3 5} _) ≡ false ∷ true ∷ false ∷ []
three-five = refl

node-three-five : node (false ∷ true ∷ false ∷ []) ≡ (3 , 5)
node-three-five = refl
