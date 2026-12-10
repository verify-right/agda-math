{-# OPTIONS --safe --without-K #-}
-- 𝔽₂², starting from the line spanned by u (rank 1), appending vectors
-- other than u. One step: the 1 vector in the line besides u keeps rank 1,
-- the 2 vectors outside the line give rank 2 (`one-step`); after two steps
-- the total is (2² − 1)² = 9 (`two-steps`).
module Combinatorics.GrowthRecurrenceExample where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.KernelCount using (total)
open import Combinatorics.GrowthRecurrence
open Punctured 2 2 (s≤s z≤n)

line : ℕ → ℕ
line 1 = 1
line _ = 0

one-step : B line 1 1 ≡ 1
one-step = refl

one-step′ : B line 1 2 ≡ 2
one-step′ = refl

two-steps : total 3 (B line 2) ≡ 9
two-steps = punctured-normalization line 2
