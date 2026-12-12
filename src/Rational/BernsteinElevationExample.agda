{-# OPTIONS --safe --without-K #-}
-- r − r² on [0, 1]: the degree-2 coefficients (0, 1/2, 0) bound it by 1/2;
-- one elevation gives (0, 1/3, 1/3, 0) and the bound 1/3, two give
-- (0, 1/4, 1/3, 1/4, 0). The true maximum is 1/4.
module Rational.BernsteinElevationExample where

open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _≤_)
import Data.Rational.Properties as ℚP
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Rational.Bernstein using (Certifies; certifies?; upper)
open import Rational.BernsteinElevation using (elevate; pad)

P : Vec ℚ 3
P = 0ℚ ∷ 1ℚ ∷ -[1+ 0 ] / 1 ∷ []

b₂ : Vec ℚ 3
b₂ = 0ℚ ∷ + 1 / 2 ∷ 0ℚ ∷ []

elevated : elevate b₂ ≡ 0ℚ ∷ + 1 / 3 ∷ + 1 / 3 ∷ 0ℚ ∷ []
elevated = refl

twice : elevate (elevate b₂) ≡ 0ℚ ∷ + 1 / 4 ∷ + 1 / 3 ∷ + 1 / 4 ∷ 0ℚ ∷ []
twice = refl

certified : Certifies 0ℚ 1ℚ (pad P) (elevate b₂)
certified = toWitness {a? = certifies? 0ℚ 1ℚ (pad P) (elevate b₂)} _

-- r − r² ≤ 1/3 on [0, 1].
third : ∀ {t} → 0ℚ ≤ t → t ≤ 1ℚ → _
third = upper 0ℚ 1ℚ (pad P) (elevate b₂) certified {M = + 1 / 3}
  (toWitness {a? = 0ℚ ℚP.≤? + 1 / 3} _ ∷ ℚP.≤-refl ∷ ℚP.≤-refl ∷ toWitness {a? = 0ℚ ℚP.≤? + 1 / 3} _ ∷ [])
