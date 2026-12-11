{-# OPTIONS --safe --without-K #-}
-- The mixed-shift forest union bound as an exact rational.
--
-- For a uniform w-subset W of ℤ/n (n odd prime) and r distinct nonzero
-- shifts modulo sign, the note's union bound over spanning forests with
-- t edges and c nontrivial components is
--   B(t) = Σ_{c=1}^{t} n^c·(2r)^t·T(c, t)·q_{t+c}/c!,
-- with T from `Combinatorics.PlaneForests` and q_k = (w)_k/(n)_k
-- (`Rational.SliceWeight`; q_k = 0 for k > w, which enforces c ≤ w − t).
-- `forest-bound` evaluates B(t) exactly. That B(⌈L/r⌉) bounds
-- Pr[m ≥ L] needs the forest encoding injection (shape, roots, labels),
-- which is not formalized here.
-- Source: HQC hypergraph-counting note §1; seed-free report §4.
open import Data.Nat.Base using (ℕ; _≤_)
module Rational.ForestBound (n w : ℕ) (w≤n : w ≤ n) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_; _^_; _!)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1/_)
import Data.Rational.Properties as QP
open import Probability.Rational using (ofℕ; ofℕ-suc-positive)
open import Combinatorics.PlaneForests using (T)
open import Rational.SliceWeight n w w≤n using (q)

-- 1/c! for c = k + 1.
inv-factorial : ℕ → ℚ
inv-factorial c = 1/_ (ofℕ (suc (ℕ.pred (c !)))) {{QP.pos⇒nonZero (ofℕ (suc (ℕ.pred (c !)))) {{ofℕ-suc-positive (ℕ.pred (c !))}}}}

-- Σ_{c=1}^{t} n^c (2r)^t T(c, t) q_{t+c} / c!.
forest-bound : (r t : ℕ) → ℚ
forest-bound r t = go t
  where
  term : ℕ → ℚ
  term c = ofℕ (n ^ c * (2 * r) ^ t * T c t) ℚ.* q (t + c) ℚ.* inv-factorial c
  go : ℕ → ℚ
  go zero = 0ℚ
  go (suc c) = term (suc c) ℚ.+ go c
