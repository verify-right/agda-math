{-# OPTIONS --safe --without-K #-}
-- Exact checks of the parameter requirements of ePrint 2025/1332
-- (Sections 4 and 6) for its three parameter sets (v, w, D, T) over the
-- KoalaBear (2³¹ − 2²⁴ + 1) and BabyBear (2³¹ − 2²⁷ + 1) fields.
-- Layer sizes c_j = C(w, v, j) come from `Combinatorics.BoundedComposition`
-- (tabulated, with `Prefix.prefix-correct`); N = Σ_{j ≤ D} c_j. Checked:
--   N ≥ max(15·2^128, 120·2^128),  p⁷ ≥ R_min,  p¹⁵ ≥ max(30N·2^128, 14400N·2^256),
--   p⁸ ≥ H_min,  p⁵ ≥ max(40·2^128, 640·2^128),
-- each maximum as two comparisons (ℕ's _⊔_ recurses in unary).
-- and that d = v(w − 1) − T is the least j with 30·c_j ≥ N.
-- These are decided by evaluation; they validate arithmetic only, not
-- security claims. Oracle: plan/reports/2025-1332-check.py.
module Combinatorics.BoundedCompositionParameters where

open import Data.Nat.Base
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.List.Base using (List; upTo)
open import Data.Bool.ListAction using (all)
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Base as Vec
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.BoundedComposition using (module Prefix)

-- Entry j of a vector, 0 outside.
at : ∀ {k} → Vec ℕ k → ℕ → ℕ
at [] _ = 0
at (x ∷ _) zero = x
at (_ ∷ xs) (suc j) = at xs j

L K : ℕ
L = 2 ^ 32
K = 2 ^ 12

infix 4 _≥ᵇ_
_≥ᵇ_ : ℕ → ℕ → Bool
x ≥ᵇ y = y ≤ᵇ x

-- All requirements for one parameter set, given the layer table.
valid : ∀ {k} (p v w T : ℕ) → Vec ℕ k → Bool
valid p v w T row =
  (N ≥ᵇ 15 * 2 ^ 128) ∧ (N ≥ᵇ 120 * 2 ^ 128) ∧
  (p ^ 7 ≥ᵇ 15 * L * K * 2 ^ 128) ∧ (p ^ 7 ≥ᵇ ((45 * K * 2 ^ 64) / 2) ^ 2 * L) ∧
  (p ^ 15 ≥ᵇ 30 * N * 2 ^ 128) ∧ (p ^ 15 ≥ᵇ 14400 * N * 2 ^ 256) ∧
  (p ^ 8 ≥ᵇ 5 * 2 ^ 128 * w * w * L * v) ∧ (p ^ 8 ≥ᵇ (60 * 2 ^ 64 * w * w * L * v) ^ 2) ∧
  (p ^ 5 ≥ᵇ 40 * 2 ^ 128) ∧ (p ^ 5 ≥ᵇ 640 * 2 ^ 128) ∧
  (30 * at row d ≥ᵇ N) ∧
  all (λ j → 30 * at row j <ᵇ N) (upTo d)
  where
  N = Vec.sum row
  d = v * (w ∸ 1) ∸ T

koala baby : ℕ
koala = 2 ^ 31 ∸ 2 ^ 24 + 1
baby = 2 ^ 31 ∸ 2 ^ 27 + 1

module S₁ = Prefix 8 77
module S₂ = Prefix 10 112
module S₃ = Prefix 26 231

koala-64-8 : valid koala 64 8 375 (S₁.row 64) ≡ true
koala-64-8 = refl

baby-64-8 : valid baby 64 8 375 (S₁.row 64) ≡ true
baby-64-8 = refl

koala-48-10 : valid koala 48 10 326 (S₂.row 48) ≡ true
koala-48-10 = refl

baby-48-10 : valid baby 48 10 326 (S₂.row 48) ≡ true
baby-48-10 = refl

koala-32-26 : valid koala 32 26 579 (S₃.row 32) ≡ true
koala-32-26 = refl

baby-32-26 : valid baby 32 26 579 (S₃.row 32) ≡ true
baby-32-26 = refl

-- N for the first set agrees with the oracle.
N₁ : Vec.sum (S₁.row 64) ≡ 64794352799107582140777498163160768386494
N₁ = refl
