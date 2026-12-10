{-# OPTIONS --safe --without-K #-}
-- u = (1, 2), u′ = (3, 1), v = (1, 1, 2), v′ = (2, 0, 1):
-- ⟨u, u′⟩⟨v, v′⟩ = 5 · 4 = 20 = ⟨u ⊗ v, u′ ⊗ v′⟩.
module Algebra.GramProductExample where

import Data.Nat.Properties as ℕP
open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.GramProduct ℕP.+-*-commutativeSemiring

u u′ : Fin 2 → ℕ
u zero = 1
u (suc _) = 2
u′ zero = 3
u′ (suc _) = 1

v v′ : Fin 3 → ℕ
v (suc (suc _)) = 2
v _ = 1
v′ zero = 2
v′ (suc zero) = 0
v′ (suc (suc _)) = 1

value : dot (tensor u v) (tensor u′ v′) ≡ 20
value = refl

theorem : dot (tensor u v) (tensor u′ v′) ≡ dot u u′ * dot v v′
theorem = tensor-dot u u′ v v′
