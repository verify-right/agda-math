{-# OPTIONS --safe --without-K #-}
-- Two parties over ℤ multiply x = 6 and y = 7 with the triple
-- a = 2 + 1, b = 4 + 1, c = 10 + 5 (c = ab = 15). They open d = 3 and
-- e = 2; the output shares 32 and 10 sum to 42.
module Secret.BeaverExample where

open import Data.Integer.Base using (ℤ; +_; _-_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Secret.Beaver +-*-commutativeRing

as bs cs : Vec ℤ 2
as = + 2 ∷ + 1 ∷ []
bs = + 4 ∷ + 1 ∷ []
cs = + 10 ∷ + 5 ∷ []

shares : outputs (+ 6 - sum as) (+ 7 - sum bs) as bs cs ≡ + 32 ∷ + 10 ∷ []
shares = refl

product : sum (outputs (+ 6 - sum as) (+ 7 - sum bs) as bs cs) ≡ + 42
product = refl
