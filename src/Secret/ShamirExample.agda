{-# OPTIONS --safe --without-K #-}
-- Threshold 1 over ℤ (node differences ±1 are units): f(X) = 5 + 3X gives
-- shares 8, 11 at points 1, 2; two shares reconstruct 5. One share at
-- point 1 reveals nothing: for secret 5 and observed share 42 the unique
-- coefficient is 37.
module Secret.ShamirExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.Newton +-*-commutativeRing using (Units)
open import Secret.Shamir +-*-commutativeRing

points : Vec ℤ 2
points = + 1 ∷ + 2 ∷ []

units : Units points
units = (λ { zero → + 1 , refl }) , (λ ()) , tt

shares : share points (+ 5) (+ 3 ∷ []) ≡ + 8 ∷ + 11 ∷ []
shares = refl

secret : reconstruct points units (share points (+ 5) (+ 3 ∷ [])) ≡ + 5
secret = refl

one-point : Units (+ 0 ∷ + 1 ∷ [])
one-point = (λ { zero → + 1 , refl }) , (λ ()) , tt

coefficient : mask (+ 1 ∷ []) one-point (+ 5) (+ 42 ∷ []) ≡ + 37 ∷ []
coefficient = refl
