{-# OPTIONS --safe --without-K #-}

-- Q(x, y) = 2x² + 2xy + y² over ℚ: 4·2·1 − 2² = 4 ≥ 0, so 8 · Q ≥ 0.
module Certificate.BinaryQuadraticExample where

open import Data.Rational.Base as ℚ using (0ℚ; 1ℚ; _≤_; _+_)
open import Data.Rational.Properties using (+-*-commutativeRing; _≤?_)
open import Relation.Nullary.Decidable using (toWitness)
open import Certificate.SumOfSquaresExample using (nonneg)
open import Certificate.BinaryQuadratic +-*-commutativeRing

positive-form : ∀ x y → 0ℚ ≤ four ℚ.* (1ℚ + 1ℚ) ℚ.* form (1ℚ + 1ℚ) (1ℚ + 1ℚ) 1ℚ x y
positive-form = scaled-nonneg nonneg {1ℚ + 1ℚ} {1ℚ + 1ℚ} {1ℚ} (toWitness {a? = 0ℚ ≤? _} _)
