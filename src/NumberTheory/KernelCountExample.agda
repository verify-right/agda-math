{-# OPTIONS --safe --without-K #-}
-- p = 3, k = 3: x ↦ 9x on ℤ/27 has kernel {0, 3, …, 24} of size 9 = 3²,
-- and x ↦ 81x kills all 27 = 3³ residues. Among x < 12, four are
-- multiples of 3.
module NumberTheory.KernelCountExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Divisibility using (_∣?_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.KernelCount

nine : kernel 2 2 3 ≡ 9
nine = refl

all : kernel 2 4 3 ≡ 27
all = refl

four : count 12 (λ x → does (3 ∣? x)) ≡ 4
four = refl

general : kernel 2 2 3 ≡ 9
general = kernel-count 2 2 3
