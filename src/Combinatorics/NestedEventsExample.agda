{-# OPTIONS --safe --without-K #-}
-- Events (A, B) = (1,1), (1,0), (1,1), (0,0): u = 3, v = 2. Disjoint
-- (I, J) with |I| = |J| = 1: C(2, 1)·C(2, 1) = 4.
module Combinatorics.NestedEventsExample where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.NestedEvents

ps : Events 4
ps = (true , true) ∷ (true , false) ∷ (true , true) ∷ (false , false) ∷ []

counted : S ps 1 1 ≡ 4
counted = refl

formula : S ps 1 1 ≡ 4
formula = selections (both (only-A (both (none [])))) 1 1
