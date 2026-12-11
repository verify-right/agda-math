{-# OPTIONS --safe --without-K #-}
-- Polynomials with interval coefficients.
--
-- If 0 ≤ r and lowₖ ≤ cₖ ≤ highₖ for every k, then
--   P_low(r) ≤ P_c(r) ≤ P_high(r)                  (`eval-mono`).
-- Proof: Horner's rule, induction on the degree, using r ≥ 0.
-- Use: a moment-linear quantity Σ cₖ rᵏ whose coefficients cₖ are known only
-- within certified intervals is bounded on [lo, hi] ⊆ [0, ∞) by a single
-- certificate for P_high (e.g. `Rational.BernsteinTree.sound`) through
-- `bounded-above`; lower bounds use −P_low the same way.
module Rational.IntervalCoefficients where

open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _+_; _*_; nonNegative)
import Data.Rational.Properties as ℚP
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise; []; _∷_)
import Algebra.Bundles
import Polynomial.Vector (Algebra.Bundles.CommutativeRing.semiring ℚP.+-*-commutativeRing) as V

eval-mono : ∀ {n} {a b : Vec ℚ n} {r} → 0ℚ ≤ r → Pointwise _≤_ a b → V.eval a r ≤ V.eval b r
eval-mono r≥0 [] = ℚP.≤-refl
eval-mono {a = x ∷ a} {y ∷ b} {r} r≥0 (x≤y ∷ rest) = ℚP.+-mono-≤ {x} {y} {r * V.eval a r} {r * V.eval b r} x≤y
  (ℚP.*-monoˡ-≤-nonNeg r {{nonNegative r≥0}} (eval-mono r≥0 rest))

-- A bound for P_high on [lo, hi] ⊆ [0, ∞) bounds every c ≤ high there.
bounded-above : ∀ {n} {c high : Vec ℚ n} {lo hi M} → 0ℚ ≤ lo → Pointwise _≤_ c high →
  (∀ r → lo ≤ r → r ≤ hi → V.eval high r ≤ M) → ∀ r → lo ≤ r → r ≤ hi → V.eval c r ≤ M
bounded-above lo≥0 c≤h H r lo≤r r≤hi = ℚP.≤-trans (eval-mono (ℚP.≤-trans lo≥0 lo≤r) c≤h) (H r lo≤r r≤hi)
