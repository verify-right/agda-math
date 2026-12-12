{-# OPTIONS --safe --without-K #-}
-- Over ℤ/4, which has zero divisors:
--   * f = 2xy is nonzero but vanishes modulo 2, so the reduction bound of
--     `Algebra.GaloisSchwartzZippel` does not apply. On the unit-separated
--     points {0, 1} it vanishes at 3 of 4 grid points: 2·3 ≤ 2·1·2² = 8.
--   * 2x has the two roots 0 and 2; 2 − 0 is not a unit, which shows the
--     hypothesis is needed.
module Algebra.UnitSeparatedRootsExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (_≤_; _*_)
open import Data.Product.Base using (_,_)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
import Data.List.Relation.Unary.All as A
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.ReductionRootBoundExample using (Z4)
open import Algebra.UnitSeparatedRoots Z4
open SchwartzZippel _≟_

f : MPoly 2 1
f = poly (poly (const 0F V.∷ const 0F V.∷ V.[]) V.∷ poly (const 0F V.∷ const 2F V.∷ V.[]) V.∷ V.[])

pts : List (Fin 4)
pts = 0F ∷ 1F ∷ []

three : zeros (evalM f) (grid pts 2) ≡ 3
three = refl

bound : 2 * 3 ≤ 8
bound = schwartz-zippel 2 f (λ { (_ , ((_ , (() , _)) , _)) }) pts (((1F , refl) A.∷ A.[]) ∷ A.[] ∷ [])
