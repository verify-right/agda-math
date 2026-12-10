{-# OPTIONS --safe --without-K #-}
-- Negation on ℤ/6 fixes 0 and 3 and pairs {1, 5}, {2, 4}: 6 = 2 + 2·2.
-- The split of Σ x over ℤ/6 is 15 = (0 + 3) + ((1 + 5) + (2 + 4)).
module Combinatorics.InvolutionSumExample where

open import Data.Fin.Base using (Fin; zero; suc; toℕ; inject₁; opposite)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties using (+-0-commutativeMonoid)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum)
open import Combinatorics.InvolutionSum +-0-commutativeMonoid

-- x ↦ −x mod 6: 0 ↦ 0 and 1 + x ↦ 5 − x.
neg : Fin 6 → Fin 6
neg zero = zero
neg (suc x) = opposite (inject₁ x)

involutive : ∀ x → neg (neg x) ≡ x
involutive zero = refl
involutive (suc zero) = refl
involutive (suc (suc zero)) = refl
involutive (suc (suc (suc zero))) = refl
involutive (suc (suc (suc (suc zero)))) = refl
involutive (suc (suc (suc (suc (suc zero))))) = refl

open Involution neg involutive

one : Fin 6 → ℕ
one _ = 1

counts : sum (fixed one) ≡ 2 × sum (pairs one) ≡ 4
counts = refl , refl

values : sum (fixed toℕ) ≡ 3 × sum (pairs toℕ) ≡ 12
values = refl , refl
