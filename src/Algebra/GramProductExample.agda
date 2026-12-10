{-# OPTIONS --safe --without-K #-}
-- u = (1), (2) and v = (1), (−1) in ℚ¹, c = (1, 1): the Schur quadratic
-- form equals the square of Σᵢ cᵢuᵢvᵢ = −1, namely 1 (`form`).
module Algebra.GramProductExample where

open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Base using (ℚ; 1ℚ; _/_)
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Algebra.Bundles
import Data.Rational.Base
open import Algebra.Properties.Semiring.Sum (Algebra.Bundles.CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)
open import Algebra.RationalOrder using (ordered; square-nonneg)
open import Algebra.GramProduct QP.+-*-commutativeRing

u v : Fin 2 → Fin 1 → ℚ
u 0F _ = 1ℚ
u 1F _ = + 2 / 1
v 0F _ = 1ℚ
v 1F _ = -[1+ 0 ] / 1

form : sum (λ i → sum (λ j → Data.Rational.Base._*_ (Data.Rational.Base._*_ 1ℚ 1ℚ) (Data.Rational.Base._*_ (inner (u i) (u j)) (inner (v i) (v j))))) ≡ 1ℚ
form = refl

nonneg : _
nonneg = schur-nonneg ordered square-nonneg u v (λ _ → 1ℚ)
