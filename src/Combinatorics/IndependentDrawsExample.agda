{-# OPTIONS --safe --without-K #-}
-- Uniform draws from Fin 3 (weights 1, counting sequences), accepting
-- 1 and 2. Of the 9 sequences of length 2, one has no accepted draw and
-- 4 have first accepted draw 1: (1, ·) three times and (0, 1).
module Combinatorics.IndependentDrawsExample where

open import Data.Nat.Base using (ℕ; _*_)
import Data.Nat.Properties as ℕP
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Maybe.Base using (is-nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.IndependentDraws ℕP.+-*-commutativeSemiring

P : Fin 3 → ℕ
P _ = 1

acc : Fin 3 → Bool
acc zero = false
acc _ = true

module D = Draws P acc

none : D.ΣV 2 (λ s → D.weight s * D.[ is-nothing (D.first s) ]) ≡ 1
none = D.failure 2

first-one : D.ΣV 2 (λ s → D.weight s * D.[ D.hits (suc zero) (D.first s) ]) ≡ 4
first-one = D.first-hit (suc zero) 2
