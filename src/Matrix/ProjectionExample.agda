{-# OPTIONS --safe --without-K #-}
-- The averaging projection P = [[½, ½], [½, ½]] on ℚ² is symmetric and
-- idempotent. For u = (1, 3): Pu = (2, 2), ‖Pu‖² = 8 ≤ ‖u‖² = 10
-- (`contracts`), and 10 = 8 + ‖u − Pu‖² = 8 + 2 (`split`).
module Matrix.ProjectionExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; ½; _/_; _≤_)
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.RationalOrder using (ordered; square-nonneg)

P : Fin 2 → Fin 2 → ℚ
P _ _ = ½

open import Matrix.Projection QP.+-*-commutativeRing P (λ _ _ → refl)
open Idempotent (λ { 0F 0F → refl ; 0F 1F → refl ; 1F 0F → refl ; 1F 1F → refl })
open Contraction ordered square-nonneg

u : Fin 2 → ℚ
u 0F = + 1 / 1
u 1F = + 3 / 1

norm-Pu : ⟨ apply u , apply u ⟩ ≡ + 8 / 1
norm-Pu = refl

contracts : ⟨ apply u , apply u ⟩ ≤ ⟨ u , u ⟩
contracts = contraction u

split : ⟨ u , u ⟩ ≡ + 10 / 1
split = refl
