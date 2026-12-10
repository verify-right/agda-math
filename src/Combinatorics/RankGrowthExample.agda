{-# OPTIONS --safe --without-K #-}
-- Pairs of vectors in 𝔽₂²: ranks 0, 1, 2 occur 1, 9, 6 times, as the
-- recurrence predicts (exhaustive enumeration with `form`), and
-- 1 + 9 + 6 = 2⁴ (`normalization`).
module Combinatorics.RankGrowthExample where

open import Data.Nat.Base using (ℕ; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Bool.Base using (if_then_else_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Product.Base using (∃; _,_; proj₁; _×_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum)
open import Ring.FiniteTable
open import NumberTheory.KernelCount using (total)

𝔽₂ : CommutativeRing _ _
𝔽₂ = ring (modular 1) (from-yes (laws? (modular 1)))

open CommutativeRing 𝔽₂ using (_*_)

inverse : ∀ y → ¬ y ≡ 0F → ∃ λ z → y * z ≡ 1F
inverse 0F ne = ⊥-elim (ne refl)
inverse 1F _ = 1F , refl

open import LinearAlgebra.ReducedEchelon.Existence (CommutativeRing.isCommutativeRing 𝔽₂) (λ ()) Data.Fin.Properties._≟_ inverse using (form)
open import Combinatorics.RankGrowth 2 2
import Data.Nat.Base
open import Combinatorics.QBinomial ℕP.+-*-commutativeSemiring 2 using (binom)

-- Rows (a, b) and (c, e).
rows : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2
rows a b c e 0F 0F = a
rows a b c e 0F 1F = b
rows a b c e 1F 0F = c
rows a b c e 1F 1F = e

rank-count : ℕ → ℕ
rank-count r = sum λ a → sum λ b → sum λ c → sum λ e → if proj₁ (form (rows a b c e)) ≡ᵇ r then 1 else 0

exhaustive : _≡_ {A = ℕ × ℕ × ℕ} (rank-count 0 , rank-count 1 , rank-count 2) (A 0 2 0 , A 0 2 1 , A 0 2 2)
exhaustive = refl

values : _≡_ {A = ℕ × ℕ × ℕ} (A 0 2 0 , A 0 2 1 , A 0 2 2) (1 , 9 , 6)
values = refl

all-pairs : total 3 (A 0 2) ≡ 16
all-pairs = normalization (s≤s z≤n) 0 z≤n 2

-- Full rank: A_2(2) = [2, 2]₂ · (4 − 1)(4 − 2) = 6.
full-rank : A 0 2 2 ≡ binom 2 2 Data.Nat.Base.* falling 2
full-rank = closed 2 2

falling-value : falling 2 ≡ 6
falling-value = refl
