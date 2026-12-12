{-# OPTIONS --safe --without-K #-}
-- A Frobenius–Witt derivation for p = 2 on A = ℤ/4, valued in A itself:
-- w(a) = 2·δ(a) with δ(a) = (a − a²)/2 mod 2, so w = (0, 0, 2, 2) on
-- (0, 1, 2, 3). The product rule w(ab) = b²w(a) + a²w(b) is decided over
-- all 16 pairs, and the power rule then gives w(3³) = 3·3⁴·w(3) = 2.
-- The sum rule holds with P₂(a, b) = ab, and `w-integer` recovers w(3).
module Algebra.FrobeniusWittExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Fin.Properties using (all?)
open import Algebra.Module.Construct.TensorUnit using () renaming (⟨module⟩ to regular)
open import Algebra.ReductionRootBoundExample using (Z4)
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Bundles
import Algebra.SaitoCarry
open import Data.Nat.Primality using (prime?)
open CommutativeRing Z4 using (_*_; _+_)

w : Fin 4 → Fin 4
w 0F = 0F
w 1F = 0F
w 2F = 2F
w 3F = 2F

open import Algebra.FrobeniusWitt Z4 (regular {R = Z4}) 1
open import Algebra.Definitions.RawSemiring (Algebra.Bundles.Semiring.rawSemiring (CommutativeRing.semiring Z4)) using (_^_)

product-rule : ∀ a b → w (a * b) ≡ (b ^ p) * w a + (a ^ p) * w b
product-rule = from-yes (all? λ a → all? λ b → w (a * b) ≟ (b ^ p) * w a + (a ^ p) * w b)

power : w (3F ^ 3) ≡ 2F
power = refl

power-rule = w-power w (cong w) product-rule 3F 2

-- The sum rule with P₂(a, b) = ab ((a + b)² − a² − b² = 2ab):
-- w(a + b) = w(a) + w(b) − ab·w(2).
open CommutativeRing Z4 using (-_)

sum-rule : ∀ a b → w (a + b) ≡ (w a + w b) + - ((a * b) * w 2F)
sum-rule = from-yes (all? λ a → all? λ b → w (a + b) ≟ (w a + w b) + - ((a * b) * w 2F))

-- w(3) = −(P(1,0) + P(1,1) + P(1,2))·w(2) = −3·2 = 2 in ℤ/4.
integer-three = SumRule.w-integer (λ a b → a * b) w sum-rule refl refl 3

-- Saito's P₂ (`Algebra.SaitoCarry.carry`) computes to ab on ℤ/4; its
-- homogeneity P₂(hx, hy) = h²·P₂(x, y) is `SaitoCarry.homogeneous`, so
-- `torsion` applies: 3·w(a) = 3²·w(a).
module P₂ = Algebra.SaitoCarry Z4 {1} (from-yes (prime? 2))

carry-is-product : ∀ a b → P₂.carry a b ≡ a * b
carry-is-product = from-yes (all? λ a → all? λ b → P₂.carry a b ≟ a * b)

sum-rule-carry : ∀ a b → w (a + b) ≡ (w a + w b) + - (P₂.carry a b * w 2F)
sum-rule-carry = from-yes (all? λ a → all? λ b → w (a + b) ≟ (w a + w b) + - (P₂.carry a b * w 2F))

homogeneous : ∀ h x y → P₂.carry (h * x) (h * y) ≡ (h ^ p) * P₂.carry x y
homogeneous = P₂.homogeneous

three-torsion = SumRule.Torsion.torsion P₂.carry w sum-rule-carry refl refl
  product-rule homogeneous P₂.carry-cong (cong w) 3 2F

-- 1 − 2 = 3 is a unit (3·3 = 1), so 2·w(a) = 0.
two-torsion = SumRule.Torsion.p-torsion P₂.carry w sum-rule-carry refl refl
  product-rule homogeneous P₂.carry-cong (cong w) 3F refl
