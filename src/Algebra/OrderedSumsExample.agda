{-# OPTIONS --safe --without-K #-}
-- The rationals as an instance: squares are nonnegative by a sign split.
-- With a = (1, −2, 3): (Σa)² = 4 ≤ 2·1 + 4·4 + 8·9 = 90; with x = 1/2:
-- Σ_{r<4} x^(r+1) = 15/16 ≤ 1 = 2x.
module Algebra.OrderedSumsExample where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Nat.Base as ℕ
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; ½; _≤_; _*_; nonNegative; nonPositive)
import Data.Rational.Properties as QP
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational using (ordered)
open import Algebra.Bundles using (CommutativeRing; Semiring)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)
import Algebra.Definitions.RawSemiring
module Pow = Algebra.Definitions.RawSemiring (Semiring.rawSemiring (CommutativeRing.semiring QP.+-*-commutativeRing))

square-nonneg : ∀ p → 0ℚ ≤ p * p
square-nonneg p with QP.≤-total 0ℚ p
... | inj₁ 0≤p = QP.nonNegative⁻¹ (p * p) {{QP.nonNeg*nonNeg⇒nonNeg p {{nonNegative 0≤p}} p {{nonNegative 0≤p}}}}
... | inj₂ p≤0 = QP.nonNegative⁻¹ (p * p) {{QP.nonPos*nonPos⇒nonNeg p {{nonPositive p≤0}} p {{nonPositive p≤0}}}}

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
