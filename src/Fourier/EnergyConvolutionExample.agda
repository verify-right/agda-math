{-# OPTIONS --safe --without-K #-}
-- ℤ/6, f = g = indicator of {0, 1, 2} over ℚ: the mixed energy is 19,
-- the value Σ r² of `Counting.EnergySumsetExample`.
module Fourier.EnergyConvolutionExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_)
import Data.Rational.Properties as ℚP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Fourier.CyclicGroup 5 using (cyclic)
open import Fourier.MixedEnergy ℚP.+-*-commutativeRing using (module On)
open On cyclic using (energy)
open import Fourier.EnergyConvolution ℚP.+-*-commutativeRing cyclic

A : Fin 6 → ℚ
A 0F = 1ℚ
A 1F = 1ℚ
A 2F = 1ℚ
A _ = 0ℚ

value : energy A A ≡ + 19 / 1
value = refl

as-norm = energy-convolution A A
