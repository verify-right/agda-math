{-# OPTIONS --safe --without-K #-}
-- Coordinate identities for fifth powers in ℤ[φ] (φ² = φ + 1).
--
-- Write y = u + vφ, N y = u² + uv − v² and
--   Q y    = u⁴ + 2u³v + 4u²v² + 3uv³ + v⁴,
--   next y = (u² + uv + v²) + v²φ.
-- Then
--   N (next y) = Q y                                (`N-next`),
--   im (y⁵) = 5v · Q y                              (`im-pow5`),
--   Q y = (N y)² + uv(u + v) · 5v                   (`Q-quartic`),
--   16 · Q y = c⁴ + 10 (cv)² + 5v⁴,  c = 2u + v     (`Q16`),
-- hence Q y ≥ 0 and 16 · Q y ≥ 5v⁴                  (`Q-nonneg`, `Q-bound`).
-- Each identity is proved once over ℤ in the coordinates u, v, so no
-- fifth power in ℤ[φ] is normalised in a client.
--
-- These are the lemmas `quartic`, `coefficient` and `quartic_bound` of
-- `GoldenFive.lean` (FLT Short project, Lean 4 / Mathlib, `FermatGap.Golden`),
-- reproved here by ring identities over ℤ. We have not compiled the Lean file.
module NumberTheory.GoldenFifthPowerIdentities where

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; _-_; -_; _≤_; +≤+)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Base as ℕ using (z≤n; zero; suc)
open import Data.Product.Base using (_,_; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.GoldenInteger using (G; _⊗_; 𝟙)
open import Algebra.GoldenInteger using (ring)
open import Algebra.GoldenEuclid using (N)
import Algebra.CoprimePower ring as CPG

Q : ℤ → ℤ → ℤ
Q u v = u * u * u * u + (+ 2) * u * u * u * v + (+ 4) * u * u * v * v + (+ 3) * u * v * v * v + v * v * v * v

next : G → G
next (u , v) = u * u + u * v + v * v , v * v

-- N(next y) = Q y.
N-next : ∀ u v → N (next (u , v)) ≡ Q u v
N-next u v = raw u v
  where
  raw : ∀ u v → (u * u + u * v + v * v) * (u * u + u * v + v * v) + (u * u + u * v + v * v) * (v * v) - (v * v) * (v * v)
        ≡ u * u * u * u + (+ 2) * u * u * u * v + (+ 4) * u * u * v * v + (+ 3) * u * v * v * v + v * v * v * v
  raw = solve-∀

-- im (y⁵) = 5v · Q y, with y⁵ = pow y 5 in the ring ℤ[φ].
private
  -- pow y k = (Pka, Pkb) in the coordinates y = u + vφ, for k ≤ 5.
  P0a P0b : ℤ → ℤ → ℤ
  P0a u v = (+ 1)
  P0b u v = (+ 0)

  P1a P1b : ℤ → ℤ → ℤ
  P1a u v = u
  P1b u v = v

  P2a P2b : ℤ → ℤ → ℤ
  P2a u v = u * u + v * v
  P2b u v = (+ 2) * u * v + v * v

  P3a P3b : ℤ → ℤ → ℤ
  P3a u v = u * u * u + (+ 3) * u * v * v + v * v * v
  P3b u v = (+ 3) * u * u * v + (+ 3) * u * v * v + (+ 2) * v * v * v

  P4a P4b : ℤ → ℤ → ℤ
  P4a u v = u * u * u * u + (+ 6) * u * u * v * v + (+ 4) * u * v * v * v + (+ 2) * v * v * v * v
  P4b u v = (+ 4) * u * u * u * v + (+ 6) * u * u * v * v + (+ 8) * u * v * v * v + (+ 3) * v * v * v * v

  P5a P5b : ℤ → ℤ → ℤ
  P5a u v = u * u * u * u * u + (+ 10) * u * u * u * v * v + (+ 10) * u * u * v * v * v + (+ 10) * u * v * v * v * v + (+ 3) * v * v * v * v * v
  P5b u v = (+ 5) * u * u * u * u * v + (+ 10) * u * u * u * v * v + (+ 20) * u * u * v * v * v + (+ 15) * u * v * v * v * v + (+ 5) * v * v * v * v * v

  step : ∀ u v a b a′ b′ → u * a + v * b ≡ a′ → u * b + v * a + v * b ≡ b′ → (u , v) ⊗ (a , b) ≡ (a′ , b′)
  step _ _ _ _ _ _ = cong₂ _,_

  s1a : ∀ u v → u * ((+ 1)) + v * ((+ 0)) ≡ u
  s1a = solve-∀
  s1b : ∀ u v → u * ((+ 0)) + v * ((+ 1)) + v * ((+ 0)) ≡ v
  s1b = solve-∀
  s1 : ∀ u v → (u , v) ⊗ (P0a u v , P0b u v) ≡ (P1a u v , P1b u v)
  s1 u v = step u v (P0a u v) (P0b u v) (P1a u v) (P1b u v) (s1a u v) (s1b u v)

  s2a : ∀ u v → u * (u) + v * (v) ≡ u * u + v * v
  s2a = solve-∀
  s2b : ∀ u v → u * (v) + v * (u) + v * (v) ≡ (+ 2) * u * v + v * v
  s2b = solve-∀
  s2 : ∀ u v → (u , v) ⊗ (P1a u v , P1b u v) ≡ (P2a u v , P2b u v)
  s2 u v = step u v (P1a u v) (P1b u v) (P2a u v) (P2b u v) (s2a u v) (s2b u v)

  s3a : ∀ u v → u * (u * u + v * v) + v * ((+ 2) * u * v + v * v) ≡ u * u * u + (+ 3) * u * v * v + v * v * v
  s3a = solve-∀
  s3b : ∀ u v → u * ((+ 2) * u * v + v * v) + v * (u * u + v * v) + v * ((+ 2) * u * v + v * v) ≡ (+ 3) * u * u * v + (+ 3) * u * v * v + (+ 2) * v * v * v
  s3b = solve-∀
  s3 : ∀ u v → (u , v) ⊗ (P2a u v , P2b u v) ≡ (P3a u v , P3b u v)
  s3 u v = step u v (P2a u v) (P2b u v) (P3a u v) (P3b u v) (s3a u v) (s3b u v)

  s4a : ∀ u v → u * (u * u * u + (+ 3) * u * v * v + v * v * v) + v * ((+ 3) * u * u * v + (+ 3) * u * v * v + (+ 2) * v * v * v) ≡ u * u * u * u + (+ 6) * u * u * v * v + (+ 4) * u * v * v * v + (+ 2) * v * v * v * v
  s4a = solve-∀
  s4b : ∀ u v → u * ((+ 3) * u * u * v + (+ 3) * u * v * v + (+ 2) * v * v * v) + v * (u * u * u + (+ 3) * u * v * v + v * v * v) + v * ((+ 3) * u * u * v + (+ 3) * u * v * v + (+ 2) * v * v * v) ≡ (+ 4) * u * u * u * v + (+ 6) * u * u * v * v + (+ 8) * u * v * v * v + (+ 3) * v * v * v * v
  s4b = solve-∀
  s4 : ∀ u v → (u , v) ⊗ (P3a u v , P3b u v) ≡ (P4a u v , P4b u v)
  s4 u v = step u v (P3a u v) (P3b u v) (P4a u v) (P4b u v) (s4a u v) (s4b u v)

  s5a : ∀ u v → u * (u * u * u * u + (+ 6) * u * u * v * v + (+ 4) * u * v * v * v + (+ 2) * v * v * v * v) + v * ((+ 4) * u * u * u * v + (+ 6) * u * u * v * v + (+ 8) * u * v * v * v + (+ 3) * v * v * v * v) ≡ u * u * u * u * u + (+ 10) * u * u * u * v * v + (+ 10) * u * u * v * v * v + (+ 10) * u * v * v * v * v + (+ 3) * v * v * v * v * v
  s5a = solve-∀
  s5b : ∀ u v → u * ((+ 4) * u * u * u * v + (+ 6) * u * u * v * v + (+ 8) * u * v * v * v + (+ 3) * v * v * v * v) + v * (u * u * u * u + (+ 6) * u * u * v * v + (+ 4) * u * v * v * v + (+ 2) * v * v * v * v) + v * ((+ 4) * u * u * u * v + (+ 6) * u * u * v * v + (+ 8) * u * v * v * v + (+ 3) * v * v * v * v) ≡ (+ 5) * u * u * u * u * v + (+ 10) * u * u * u * v * v + (+ 20) * u * u * v * v * v + (+ 15) * u * v * v * v * v + (+ 5) * v * v * v * v * v
  s5b = solve-∀
  s5 : ∀ u v → (u , v) ⊗ (P4a u v , P4b u v) ≡ (P5a u v , P5b u v)
  s5 u v = step u v (P4a u v) (P4b u v) (P5a u v) (P5b u v) (s5a u v) (s5b u v)


  pow-5 : ∀ u v → CPG.pow (u , v) 5 ≡ (P5a u v , P5b u v)
  pow-5 u v = trans (cong (y ⊗_) c4) (s5 u v)
    where
    y = u , v
    c1 : CPG.pow y 1 ≡ (P1a u v , P1b u v)
    c1 = s1 u v
    c2 : CPG.pow y 2 ≡ (P2a u v , P2b u v)
    c2 = trans (cong (y ⊗_) c1) (s2 u v)
    c3 : CPG.pow y 3 ≡ (P3a u v , P3b u v)
    c3 = trans (cong (y ⊗_) c2) (s3 u v)
    c4 : CPG.pow y 4 ≡ (P4a u v , P4b u v)
    c4 = trans (cong (y ⊗_) c3) (s4 u v)

  P5b-raw : ∀ u v → (+ 5) * u * u * u * u * v + (+ 10) * u * u * u * v * v + (+ 20) * u * u * v * v * v + (+ 15) * u * v * v * v * v + (+ 5) * v * v * v * v * v ≡ (+ 5) * v * (u * u * u * u + (+ 2) * u * u * u * v + (+ 4) * u * u * v * v + (+ 3) * u * v * v * v + v * v * v * v)
  P5b-raw = solve-∀

im-pow5 : ∀ u v → proj₂ (CPG.pow (u , v) 5) ≡ (+ 5) * v * Q u v
im-pow5 u v = trans (cong proj₂ (pow-5 u v)) (P5b-raw u v)

Q-quartic : ∀ u v → Q u v ≡ N (u , v) * N (u , v) + (u * v * (u + v)) * ((+ 5) * v)
Q-quartic u v = raw u v
  where
  raw : ∀ u v → u * u * u * u + (+ 2) * u * u * u * v + (+ 4) * u * u * v * v + (+ 3) * u * v * v * v + v * v * v * v
        ≡ (u * u + u * v - v * v) * (u * u + u * v - v * v) + (u * v * (u + v)) * ((+ 5) * v)
  raw = solve-∀

-- 16 Q = c⁴ + 10 (cv)² + 5 v⁴ with c = 2u + v, written with squares.
c : ℤ → ℤ → ℤ
c u v = (+ 2) * u + v

Q16 : ∀ u v → (+ 16) * Q u v ≡ (c u v * c u v) * (c u v * c u v) + (+ 10) * ((c u v * v) * (c u v * v)) + (+ 5) * ((v * v) * (v * v))
Q16 u v = raw u v
  where
  raw : ∀ u v → (+ 16) * (u * u * u * u + (+ 2) * u * u * u * v + (+ 4) * u * u * v * v + (+ 3) * u * v * v * v + v * v * v * v)
        ≡ (((+ 2) * u + v) * ((+ 2) * u + v)) * (((+ 2) * u + v) * ((+ 2) * u + v))
          + (+ 10) * ((((+ 2) * u + v) * v) * (((+ 2) * u + v) * v)) + (+ 5) * ((v * v) * (v * v))
  raw = solve-∀

sq-nonneg : ∀ a → + 0 ≤ a * a
sq-nonneg (+ zero) = +≤+ z≤n
sq-nonneg (+ suc n) = +≤+ z≤n
sq-nonneg -[1+ n ] = +≤+ z≤n

private
  scaled : ∀ k a → + 0 ≤ a * a → + 0 ≤ + k * (a * a)
  scaled k a h = ZP.≤-trans (ZP.≤-reflexive (sym (ZP.*-zeroʳ (+ k)))) (ZP.*-monoˡ-≤-nonNeg (+ k) h)

  sums : ∀ {x y z} → + 0 ≤ x → + 0 ≤ y → z ≤ (x + y) + z
  sums {x} {y} {z} hx hy = ZP.≤-trans (ZP.≤-reflexive (sym (ZP.+-identityˡ z))) (ZP.+-monoˡ-≤ z (ZP.+-mono-≤ hx hy))

-- 5 v⁴ ≤ 16 Q.
Q-bound : ∀ u v → (+ 5) * ((v * v) * (v * v)) ≤ (+ 16) * Q u v
Q-bound u v = P.subst ((+ 5) * ((v * v) * (v * v)) ≤_) (sym (Q16 u v))
  (sums (sq-nonneg (c u v * c u v)) (scaled 10 (c u v * v) (sq-nonneg (c u v * v))))

-- 0 ≤ Q.
Q-nonneg : ∀ u v → + 0 ≤ Q u v
Q-nonneg u v = go (Q u v) (ZP.≤-trans (scaled 5 (v * v) (sq-nonneg (v * v))) (Q-bound u v))
  where
  go : ∀ q → + 0 ≤ (+ 16) * q → + 0 ≤ q
  go (+ n) _ = +≤+ z≤n
