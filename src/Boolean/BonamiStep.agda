{-# OPTIONS --safe --without-K #-}
-- The arithmetic core of the Bonami lemma's induction step.
--
-- Write f(x, s) = g(x) + s·h(x) with s = ±1. Averaging over s,
--   (a + b)⁴ + (a − b)⁴ = 2(a⁴ + 6a²b² + b⁴),  (a + b)² + (a − b)² = 2(a² + b²)
-- (`fourth-moment`, `second-moment`), so with G = Σg⁴, H = Σh⁴, X = Σg²h²,
-- A = Σg², B = Σh² the step needs
--   G ≤ 9c·A², H ≤ c·B², X² ≤ G·H  ⟹  G + 6X + H ≤ 9c·(A + B)²     (`step`),
-- where c = 9^(d−1), the first two are the induction hypotheses for g
-- (degree ≤ d) and h (degree ≤ d − 1), and X² ≤ G·H is Cauchy–Schwarz.
-- Proof: X² ≤ 9c²A²B² gives X ≤ 3cAB (`square-≤`), and then
-- 9cA² + 18cAB + cB² ≤ 9c(A + B)².
-- Reference: R. O'Donnell, Analysis of Boolean Functions (2014), §9.1,
-- Bonami Lemma (Theorem 9.21 and its proof). Lean counterpart: tcslib,
-- TCSlib/BooleanAnalysis/Hypercontractivity.
module Boolean.BonamiStep where

open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; _<_)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)

fourth-moment : ∀ (a b : ℤ) → (a ℤ.+ b) ℤ.* (a ℤ.+ b) ℤ.* ((a ℤ.+ b) ℤ.* (a ℤ.+ b)) ℤ.+ (a ℤ.- b) ℤ.* (a ℤ.- b) ℤ.* ((a ℤ.- b) ℤ.* (a ℤ.- b))
  ≡ ℤ.+ 2 ℤ.* (a ℤ.* a ℤ.* (a ℤ.* a) ℤ.+ ℤ.+ 6 ℤ.* (a ℤ.* a ℤ.* (b ℤ.* b)) ℤ.+ b ℤ.* b ℤ.* (b ℤ.* b))
fourth-moment = solve
  where open import Data.Integer.Tactic.RingSolver using () renaming (solve-∀ to solve)

second-moment : ∀ (a b : ℤ) → (a ℤ.+ b) ℤ.* (a ℤ.+ b) ℤ.+ (a ℤ.- b) ℤ.* (a ℤ.- b) ≡ ℤ.+ 2 ℤ.* (a ℤ.* a ℤ.+ b ℤ.* b)
second-moment = solve
  where open import Data.Integer.Tactic.RingSolver using () renaming (solve-∀ to solve)

-- x² ≤ y² ⇒ x ≤ y over ℕ.
square-≤ : ∀ {x y} → x * x ≤ y * y → x ≤ y
square-≤ {x} {y} h with ≤-<-connex x y
... | inj₁ x≤y = x≤y
... | inj₂ y<x = ⊥-elim (<⇒≱ (*-mono-< y<x y<x) h)

step : ∀ c G H X A B → G ≤ 9 * c * (A * A) → H ≤ c * (B * B) → X * X ≤ G * H →
  G + 6 * X + H ≤ 9 * c * ((A + B) * (A + B))
step c G H X A B hG hH hX = ≤-trans (+-mono-≤ (+-mono-≤ hG (*-monoʳ-≤ 6 X≤)) (≤-trans hH (*-monoˡ-≤ (B * B) (m≤n*m c 9)))) (≤-reflexive (expand c A B))
  where
  X≤ : X ≤ 3 * c * (A * B)
  X≤ = square-≤ (≤-trans hX (≤-trans (*-mono-≤ hG hH) (≤-reflexive (sq c A B))))
    where
    sq : ∀ c A B → 9 * c * (A * A) * (c * (B * B)) ≡ 3 * c * (A * B) * (3 * c * (A * B))
    sq = solve-∀
  expand : ∀ c A B → 9 * c * (A * A) + 6 * (3 * c * (A * B)) + 9 * c * (B * B) ≡ 9 * c * ((A + B) * (A + B))
  expand = solve-∀
