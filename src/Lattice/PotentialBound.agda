{-# OPTIONS --safe --without-K #-}
-- Few steps for a geometrically shrinking integer potential.
--
-- If d₀, d₁, … are natural numbers with 4·d_{t+1} ≤ 3·d_t, then
--   4ᵗ·d_t ≤ 3ᵗ·d₀                                              (`shrink`),
-- and if moreover d_t ≥ 1, then 4ᵗ ≤ 3ᵗ·d₀                       (`steps`):
-- at most log_{4/3} d₀ steps are possible. In LLL, d is the product of
-- the prefix Gram determinants of an integer basis (`Lattice.IntegralGram`),
-- every exchange multiplies it by at most δ = 3/4
-- (`Lattice.SwapPotential.potential-drop`, `Lattice.GramPermute`), and size
-- reduction keeps it (`Lattice.GramCombination.unitriangular`); so the
-- number of exchanges is bounded by log_{4/3} of the initial potential.
-- Reference: A. K. Lenstra, H. W. Lenstra, L. Lovász, "Factoring
-- polynomials with rational coefficients", Math. Ann. 261 (1982),
-- 515–534, §1 (termination of the reduction algorithm).
module Lattice.PotentialBound where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality

shrink : ∀ (d : ℕ → ℕ) → (∀ t → 4 * d (suc t) ≤ 3 * d t) → ∀ t → 4 ^ t * d t ≤ 3 ^ t * d 0
shrink d step zero = ≤-refl
shrink d step (suc t) = begin
  4 ^ suc t * d (suc t)     ≡⟨ arrange (4 ^ t) (d (suc t)) ⟩
  4 ^ t * (4 * d (suc t))   ≤⟨ *-monoʳ-≤ (4 ^ t) (step t) ⟩
  4 ^ t * (3 * d t)         ≡⟨ swap (4 ^ t) (d t) ⟩
  3 * (4 ^ t * d t)         ≤⟨ *-monoʳ-≤ 3 (shrink d step t) ⟩
  3 * (3 ^ t * d 0)         ≡⟨ sym (*-assoc 3 (3 ^ t) (d 0)) ⟩
  3 ^ suc t * d 0 ∎
  where
  open ≤-Reasoning
  arrange : ∀ a b → 4 * a * b ≡ a * (4 * b)
  arrange a b = trans (cong (_* b) (*-comm 4 a)) (*-assoc a 4 b)
  swap : ∀ a b → a * (3 * b) ≡ 3 * (a * b)
  swap a b = trans (sym (*-assoc a 3 b)) (trans (cong (_* b) (*-comm a 3)) (*-assoc 3 a b))

steps : ∀ (d : ℕ → ℕ) → (∀ t → 4 * d (suc t) ≤ 3 * d t) → (∀ t → 1 ≤ d t) → ∀ t → 4 ^ t ≤ 3 ^ t * d 0
steps d step pos t = ≤-trans (≤-trans (≤-reflexive (sym (*-identityʳ (4 ^ t)))) (*-monoʳ-≤ (4 ^ t) (pos t))) (shrink d step t)
