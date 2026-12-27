{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Examples for `NumberTheory.PythagoreanTriple`
--
-- The classification, run on (3, 4, 5) and (5, 12, 13), returns the
-- parameters (M, n) = (2, ±1) and (3, ±2).  The signs of n are the ones the
-- proof produces; (M, −n) gives the same triple.
------------------------------------------------------------------------
module NumberTheory.PythagoreanTripleExample where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _*_; -_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.PythagoreanTriple

triple-3-4-5 = pythagorean-classification {+ 3} {+ 4} 5 (+ 1 , refl) (-[1+ 0 ] , + 1 , refl) refl

triple-5-12-13 = pythagorean-classification {+ 5} {+ 12} 13 (+ 2 , refl) (+ 5 , -[1+ 1 ] , refl) refl

M-3-4-5 : proj₁ triple-3-4-5 ≡ 2
M-3-4-5 = refl

n-3-4-5 : proj₁ (proj₂ triple-3-4-5) ≡ + 1
n-3-4-5 = refl

M-5-12-13 : proj₁ triple-5-12-13 ≡ 3
M-5-12-13 = refl

n-5-12-13 : proj₁ (proj₂ triple-5-12-13) ≡ + 2
n-5-12-13 = refl

-- The converse on (M, n) = (2, 1): (4 − 1)² + (2·2·1)² = (4 + 1)².
converse-2-1 : (+ 2 * + 2 + - (+ 1 * + 1)) * (+ 2 * + 2 + - (+ 1 * + 1)) + (+ 2 * (+ 2 * + 1)) * (+ 2 * (+ 2 * + 1))
  ≡ (+ 2 * + 2 + + 1 * + 1) * (+ 2 * + 2 + + 1 * + 1)
converse-2-1 = pythagorean-converse (+ 2) (+ 1)
