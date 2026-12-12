{-# OPTIONS --safe --without-K #-}
-- Birthday bound: the collision probability of q uniform values in a set
-- of size N is at most C(q, 2)/N.
--
-- With (N)_q = `Probability.Injective.falling` (the number of
-- collision-free q-tuples, `Probability.Injective.injective-count`):
--   N·N^q ≤ N·(N)_q + C(q, 2)·N^q                         (`birthday`),
-- i.e. 1 − (N)_q/N^q ≤ C(q, 2)/N, stated over ℕ without division.
-- Proof by induction on q, using (N)_q ≤ N^q (`falling-≤-power`) and
-- N ≤ (N − q) + q.
module Counting.Birthday where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym)
open import Probability.Injective using (falling)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

-- C(q, 2) = 0 + 1 + ⋯ + (q − 1).
pairs : ℕ → ℕ
pairs zero = 0
pairs (suc q) = q + pairs q

falling-≤-power : ∀ N q → falling N q ≤ N ^ q
falling-≤-power N zero = NP.≤-refl
falling-≤-power N (suc q) = NP.*-mono-≤ (NP.m∸n≤m N q) (falling-≤-power N q)

birthday : ∀ N q → N * N ^ q ≤ N * falling N q + pairs q * N ^ q
birthday N zero = NP.≤-reflexive (sym (NP.+-identityʳ _))
birthday N (suc q) = begin
  N * (N * N ^ q)                                  ≤⟨ NP.*-monoʳ-≤ N (birthday N q) ⟩
  N * (N * f + pairs q * N ^ q)                    ≡⟨ e₁ ⟩
  N * (N * f) + pairs q * (N * N ^ q)              ≤⟨ NP.+-monoˡ-≤ (pairs q * (N * N ^ q)) (NP.*-monoʳ-≤ N split) ⟩
  N * ((N ∸ q) * f + q * f) + pairs q * (N * N ^ q) ≡⟨ e₂ ⟩
  N * ((N ∸ q) * f) + (N * q * f + pairs q * (N * N ^ q)) ≤⟨ NP.+-monoʳ-≤ (N * ((N ∸ q) * falling N q)) (NP.+-monoˡ-≤ (pairs q * (N * N ^ q)) (NP.*-monoʳ-≤ (N * q) (falling-≤-power N q))) ⟩
  N * ((N ∸ q) * f) + (N * q * N ^ q + pairs q * (N * N ^ q)) ≡⟨ e₃ ⟩
  N * ((N ∸ q) * f) + (q + pairs q) * (N * N ^ q) ∎
  where
  open NP.≤-Reasoning
  f = falling N q
  P = pairs q
  split : N * f ≤ (N ∸ q) * f + q * f
  split = NP.≤-trans (NP.*-monoˡ-≤ f (NP.≤-trans (NP.m≤n+m∸n N q) (NP.≤-reflexive (NP.+-comm q (N ∸ q))))) (NP.≤-reflexive (NP.*-distribʳ-+ f (N ∸ q) q))
  r1 : ∀ N f P X → N * (N * f + P * X) ≡ N * (N * f) + P * (N * X)
  r1 = solve-∀
  r2 : ∀ N d q f P X → N * (d * f + q * f) + P * (N * X) ≡ N * (d * f) + (N * q * f + P * (N * X))
  r2 = solve-∀
  r3 : ∀ N d q f P X → N * (d * f) + (N * q * X + P * (N * X)) ≡ N * (d * f) + (q + P) * (N * X)
  r3 = solve-∀
  e₁ : N * (N * f + P * N ^ q) ≡ N * (N * f) + P * (N * N ^ q)
  e₁ = r1 N f P (N ^ q)
  e₂ : N * ((N ∸ q) * f + q * f) + P * (N * N ^ q) ≡ N * ((N ∸ q) * f) + (N * q * f + P * (N * N ^ q))
  e₂ = r2 N (N ∸ q) q f P (N ^ q)
  e₃ : N * ((N ∸ q) * f) + (N * q * N ^ q + P * (N * N ^ q)) ≡ N * ((N ∸ q) * f) + (q + P) * (N * N ^ q)
  e₃ = r3 N (N ∸ q) q f P (N ^ q)

-- N = 365, q = 23: C(23,2) = 253.
pairs-23 : pairs 23 ≡ 253
pairs-23 = refl
