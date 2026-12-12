------------------------------------------------------------------------
-- Montgomery reduction (REDC)
--
-- Let N, R > 0 and N′ with N·N′ + 1 = k·R (so N′ = −N⁻¹ mod R).  For
-- T, put m = ((T mod R)·N′) mod R and t = (T + m N) / R.  Then
--
--   * exact      : the division is exact, t · R = T + m N;
--   * congruent  : t · R ≡ T (mod N), i.e. t ≡ T R⁻¹ (mod N);
--   * bound      : if T < R N then t < 2 N, so one conditional
--                  subtraction of N gives the canonical residue.
--
-- With R a power of two, mod R and / R are bit operations, so modular
-- multiplication needs no division by N.  The theorems hold for any R
-- with N·N′ + 1 ≡ 0 (mod R); when gcd(N, R) = 1 such N′ exists.
--
-- Reference: P. L. Montgomery, "Modular multiplication without trial
-- division", Mathematics of Computation 44(170), 1985, 519–521,
-- doi:10.1090/S0025-5718-1985-0777282-X (algorithm REDC and its
-- correctness).  Barrett reduction is proved in agda-hqc `HQC.Barrett`.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

open import Data.Nat.Base using (ℕ; NonZero; _+_; _*_; _/_; _%_; _<_; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Arithmetic.Montgomery (N R N′ k : ℕ) .{{_ : NonZero N}} .{{_ : NonZero R}}
  (inverse : N * N′ + 1 ≡ k * R) where

open import Data.Nat.DivMod
  using (m≡m%n+[m/n]*n; [m+kn]%n≡m%n; m*n%n≡0; m%n<n; m*n/n≡m)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; module ≡-Reasoning)

reduce-m : ℕ → ℕ
reduce-m T = ((T % R) * N′) % R

redc : ℕ → ℕ
redc T = (T + reduce-m T * N) / R

module _ (T : ℕ) where

  private
    t₀ = T % R
    q  = T / R
    m  = reduce-m T
    q′ = (t₀ * N′) / R

    -- (T + m N) + q′ N · R = (t₀ k + q) · R.
    key : (T + m * N) + (q′ * N) * R ≡ (t₀ * k + q) * R
    key = begin
      (T + m * N) + (q′ * N) * R
        ≡⟨ cong (λ x → (x + m * N) + (q′ * N) * R) (m≡m%n+[m/n]*n T R) ⟩
      (t₀ + q * R + m * N) + (q′ * N) * R
        ≡⟨ law₁ t₀ q R m N q′ ⟩
      t₀ + q * R + (m + q′ * R) * N
        ≡⟨ cong (λ x → t₀ + q * R + x * N) (sym (m≡m%n+[m/n]*n (t₀ * N′) R)) ⟩
      t₀ + q * R + (t₀ * N′) * N
        ≡⟨ law₂ t₀ q R N′ N ⟩
      t₀ * (N * N′ + 1) + q * R
        ≡⟨ cong (λ x → t₀ * x + q * R) inverse ⟩
      t₀ * (k * R) + q * R
        ≡⟨ law₃ t₀ k R q ⟩
      (t₀ * k + q) * R ∎
      where
      open ≡-Reasoning
      law₁ : ∀ t q R m N q′ → (t + q * R + m * N) + (q′ * N) * R ≡ t + q * R + (m + q′ * R) * N
      law₁ = solve-∀
      law₂ : ∀ t q R N′ N → t + q * R + (t * N′) * N ≡ t * (N * N′ + 1) + q * R
      law₂ = solve-∀
      law₃ : ∀ t k R q → t * (k * R) + q * R ≡ (t * k + q) * R
      law₃ = solve-∀

  divisible : (T + m * N) % R ≡ 0
  divisible = begin
    (T + m * N) % R                    ≡⟨ sym ([m+kn]%n≡m%n (T + m * N) (q′ * N) R) ⟩
    ((T + m * N) + (q′ * N) * R) % R   ≡⟨ cong (_% R) key ⟩
    ((t₀ * k + q) * R) % R             ≡⟨ m*n%n≡0 (t₀ * k + q) R ⟩
    0                                  ∎
    where open ≡-Reasoning

  exact : redc T * R ≡ T + m * N
  exact = sym (trans (m≡m%n+[m/n]*n (T + m * N) R) (cong (_+ redc T * R) divisible))

  congruent : (redc T * R) % N ≡ T % N
  congruent = trans (cong (_% N) exact) ([m+kn]%n≡m%n T m N)

  bound : T < R * N → redc T < 2 * N
  bound T<RN = ℕP.*-cancelʳ-< R (redc T) (2 * N) (begin-strict
    redc T * R       ≡⟨ exact ⟩
    T + m * N        <⟨ ℕP.+-mono-<-≤ T<RN (ℕP.*-monoˡ-≤ N (ℕP.<⇒≤ (m%n<n (t₀ * N′) R))) ⟩
    R * N + R * N    ≡⟨ law R N ⟩
    2 * N * R        ∎)
    where
    open ℕP.≤-Reasoning
    law : ∀ R N → R * N + R * N ≡ 2 * N * R
    law = solve-∀
