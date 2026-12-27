{-# OPTIONS --safe --without-K #-}
-- ⌊7/2⌋ = 3 and ⌊−7/2⌋ = −4, with 3 ≤ 7/2 < 4 (`bracket`).
module Rational.FloorExample where

open import Data.Integer.Base using (+_; -[1+_])
import Data.Integer.Base
open import Data.Rational.Base using (_/_; floor; _≤_; _<_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Rational.Floor
open import Algebra.IntegerRational using (ι)

seven-halves : floor (+ 7 / 2) ≡ + 3
seven-halves = refl

minus : floor (-[1+ 6 ] / 2) ≡ -[1+ 3 ]
minus = refl

bracket : ι (floor (+ 7 / 2)) ≤ + 7 / 2 × + 7 / 2 < ι (floor (+ 7 / 2) Data.Integer.Base.+ + 1)
bracket = floor-below (+ 7 / 2) , floor-above (+ 7 / 2)

