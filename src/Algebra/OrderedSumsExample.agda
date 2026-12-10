{-# OPTIONS --safe --without-K #-}
-- The rationals as an instance (`Algebra.RationalOrder`).
-- With a = (1, −2, 3): (Σa)² = 4 ≤ 2·1 + 4·4 + 8·9 = 90; with x = 1/2:
-- Σ_{r<4} x^(r+1) = 15/16 ≤ 1 = 2x.
module Algebra.OrderedSumsExample where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Nat.Base as ℕ
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; ½; _≤_; _*_; nonNegative; nonPositive)
import Data.Rational.Properties as QP
open import Data.Integer.Base using (+_; -[1+_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.RationalOrder using (ordered; square-nonneg)
open import Algebra.Bundles using (CommutativeRing; Semiring)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)
import Algebra.Definitions.RawSemiring
module Pow = Algebra.Definitions.RawSemiring (Semiring.rawSemiring (CommutativeRing.semiring QP.+-*-commutativeRing))

open import Algebra.OrderedSums QP.+-*-commutativeRing ordered square-nonneg

a : Fin 3 → ℚ
a zero = 1ℚ
a (suc zero) = ℚ.- (1ℚ ℚ.+ 1ℚ)
a (suc (suc zero)) = 1ℚ ℚ.+ 1ℚ ℚ.+ 1ℚ

bound : sum a * sum a ≤ _
bound = sq-sum-le a

left : sum a * sum a ≡ 1ℚ ℚ.+ 1ℚ ℚ.+ 1ℚ ℚ.+ 1ℚ
left = refl

halves : sum {4} (λ r → ½ Pow.^ ℕ.suc (toℕ r)) ≤ two * ½
halves = geometric-partial 4 (QP.nonNegative⁻¹ ½) (QP.≤-reflexive refl)
