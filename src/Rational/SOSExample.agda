{-# OPTIONS --safe --without-K #-}
-- (1) 1/4 − r + r² = (r − 1/2)²: r − r² ≤ 1/4 for all r ∈ ℚ, a global form
--     of the interval bound in `Rational.BernsteinTreeExample`.
-- (2) 1 − 2r + 2r² = (r − 1)² + r².
-- (3) A wrong weight (−1) is rejected.
module Rational.SOSExample where

open import Data.Bool.Base using (false)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _≤_)
import Data.Rational.Properties as ℚP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (_∷_; [])
import Data.Vec.Base
open import Relation.Nullary.Decidable using (toWitness; isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.Dense ℚP.+-*-commutativeRing using (con; _▹_)
import Algebra.Bundles
import Polynomial.Vector (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) as V
open import Rational.SOS

P₁ P₂ : Data.Vec.Base.Vec ℚ 3
P₁ = + 1 / 4 ∷ -[1+ 0 ] / 1 ∷ 1ℚ ∷ []
P₂ = 1ℚ ∷ -[1+ 1 ] / 1 ∷ + 2 / 1 ∷ []

global : ∀ r → 0ℚ ≤ V.eval P₁ r
global = nonneg 1 P₁ cert (toWitness {a? = certifies? 1 P₁ cert} _)
  where cert = (1ℚ , (-[1+ 0 ] / 2 ▹ con 1ℚ)) ∷ []

two-squares : ∀ r → 0ℚ ≤ V.eval P₂ r
two-squares = nonneg 1 P₂ cert (toWitness {a? = certifies? 1 P₂ cert} _)
  where cert = (1ℚ , (-[1+ 0 ] / 1 ▹ con 1ℚ)) ∷ (1ℚ , (0ℚ ▹ con 1ℚ)) ∷ []

rejected : isYes (certifies? 1 (-[1+ 0 ] / 1 ∷ 0ℚ ∷ 0ℚ ∷ []) ((-[1+ 0 ] / 1 , (1ℚ ▹ con 0ℚ)) ∷ [])) ≡ false
rejected = refl
