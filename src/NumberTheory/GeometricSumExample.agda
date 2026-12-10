{-# OPTIONS --safe --without-K #-}
-- Over ℤ with α = 4, ℓ = d = 3, N = 2: 3 ∣ 4 − 1, so 3² divides
-- Σ_{i<9} 4ⁱ = (4⁹ − 1)/3 = 87381 = 9 · 9709.
module NumberTheory.GeometricSumExample where

open import Data.Integer.Base using (ℤ; +_; _-_)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Definitions.RawMagma (CommutativeRing.*-rawMagma +-*-commutativeRing) using (_∣_; _,_)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring +-*-commutativeRing) using (_^_)
open import Algebra.RangeSum (CommutativeRing.semiring +-*-commutativeRing) using (sum)
open import NumberTheory.GeometricSum +-*-commutativeRing

value : geom (+ 4) 9 ≡ + 87381
value = refl

divisible : (+ 3) ^ 2 ∣ geom (+ 4) 9
divisible = geom-divisible {+ 3} (+ 4) 3 2 (+ 1 , refl) (+ 1 , refl)

-- F = 3, N = 2, P = (1, 2, 5): G = 9·1 + 3·2 + 5 = 20, Σ P = 8, and
-- F − 1 = 2 divides 12.
components : ℕ → ℤ
components 0 = + 1
components 1 = + 2
components _ = + 5

homogenized : homogenize (+ 3) 2 components ≡ + 20
homogenized = refl

agree : (+ 3) - + 1 ∣ homogenize (+ 3) 2 components - sum 3 components
agree = homogenize-divides (+ 3) 2 components
