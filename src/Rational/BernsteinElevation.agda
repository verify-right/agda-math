{-# OPTIONS --safe --without-K #-}
-- Degree elevation of Bernstein coefficients (untrusted generator).
--
-- A polynomial with Bernstein coefficients b₀, …, b_d (degree d) has
-- degree-(d+1) coefficients
--   b′ᵢ = (i/(d+1))·bᵢ₋₁ + (1 − i/(d+1))·bᵢ,   i = 0, …, d+1
-- (`elevate`), and P is padded with a zero top coefficient (`pad`).
-- Elevated coefficients lie in the convex hull of the old ones and
-- converge to the values of P, so bounds max bᵢ tighten. Soundness does not
-- depend on this formula: `Rational.Bernstein.certifies?` re-checks the
-- elevated vector exactly.
-- Reference: Farouki, "The Bernstein polynomial basis: a centennial
-- retrospective", CAGD 29 (2012), §4 (degree elevation).
module Rational.BernsteinElevation where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; toℕ; inject₁)
import Data.Fin.Base as F
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; _/_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; _∷ʳ_)

-- The coefficient bᵢ for i ∈ {0, …, d+1}, with b_{d+1} := 0 (its weight is 0).
private
  at : ∀ {d} → Vec ℚ (suc d) → Fin (suc (suc d)) → ℚ
  at b i = lookup (b ∷ʳ 0ℚ) i

  -- b_{i−1}, with b_{−1} := 0 (its weight is 0).
  before : ∀ {d} → Vec ℚ (suc d) → Fin (suc (suc d)) → ℚ
  before b F.zero = 0ℚ
  before b (F.suc i) = lookup b i

elevate : ∀ {d} → Vec ℚ (suc d) → Vec ℚ (suc (suc d))
elevate {d} b = tabulate λ i → let w = + toℕ i / suc d in w * before b i + (1ℚ - w) * at b i

pad : ∀ {d} → Vec ℚ (suc d) → Vec ℚ (suc (suc d))
pad c = c ∷ʳ 0ℚ
