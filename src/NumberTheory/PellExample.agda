{-# OPTIONS --safe --without-K #-}

-- d = 2: powers of 3 + 2√2 give (17, 12) and (99, 70).
module NumberTheory.PellExample where

open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.Pell (+ 2)
open Q using (_+√_)

fundamental : Solution (+ 3 +√ + 2)
fundamental = refl

third : power (+ 3 +√ + 2) 3 ≡ (+ 99 +√ + 70)
third = refl

third-solves : Solution (power (+ 3 +√ + 2) 3)
third-solves = power-solution {+ 3 +√ + 2} fundamental 3
