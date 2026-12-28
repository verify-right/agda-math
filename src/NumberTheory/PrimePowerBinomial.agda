{-# OPTIONS --safe --without-K #-}
-- p ∣ C(pᵉ, k) for 0 < k < pᵉ (p prime).
--
-- `NumberTheory.Valuation.factorize` writes k = pᵃ·u with p ∤ u; the rest is
-- `Algebra.PrimePowerBinomial.prime-divides-choose` (agda-polynomial-algebra),
-- which also gives the stronger p^(e ∸ a) ∣ C(pᵉ, k).
-- The case e = 1 is `Algebra.Frobenius.prime-divides`.
-- Reference: Kummer's theorem (1852) specializes to this; Mathlib
-- `Nat.Prime.dvd_choose_pow` (Mathlib/Data/Nat/Choose/Dvd.lean).
open import Data.Nat.Base using (ℕ)
module NumberTheory.PrimePowerBinomial (q : ℕ) where

open import Data.Nat.Base using (_<_; _^_; >-nonZero)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Primality using (Prime)
open import Algebra.PrimePowerBinomial using (prime-divides-choose)
open import NumberTheory.Valuation q using (p; Factorization; factorize; exponent; equation; coprime)

prime-power-divides : Prime p → ∀ e k → 0 < k → k < p ^ e → p ∣ (p ^ e) C k
prime-power-divides pr e k 0<k = prime-divides-choose pr e (exponent F) (equation F) (coprime F)
  where
  F : Factorization k
  F = factorize k {{>-nonZero 0<k}}
