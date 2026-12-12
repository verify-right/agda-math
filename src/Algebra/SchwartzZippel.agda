{-# OPTIONS --safe --without-K #-}
-- The Schwartz–Zippel lemma on grids, constructively.
--
-- Over a commutative ring with decidable equality and no zero divisors,
-- let S be a list of s pairwise distinct points.
--   * Univariate: a nonzero coefficient vector of degree ≤ d vanishes at no
--     more than d points of S                       (`univariate`).
--   * Multivariate: a polynomial in k variables with degree ≤ d in each
--     variable (`MPoly k d`, nested coefficient vectors) that is not the
--     zero polynomial vanishes on at most k·d·s^(k−1) points of Sᵏ, stated
--     without subtraction as
--         s · #{x ∈ Sᵏ : f(x) = 0} ≤ k · d · sᵏ        (`schwartz-zippel`),
--     i.e. Pr_{x ← Sᵏ}[f(x) = 0] ≤ k·d/s.
-- Proof of the step: write f = Σᵢ gᵢ(xs)·xⁱ and fix a nonzero coefficient g.
-- For each xs, the univariate slice has ≤ d zeros unless all its
-- coefficients vanish, which forces g(xs) = 0; so the zeros over x number
-- at most d + s·[g(xs) = 0]. Sum over xs and apply induction to g.
-- Instance of `Algebra.SchwartzZippel.FromRoots` with Sep = distinctness and the
-- domain root bound `Polynomial.Roots.IntegralDomain.roots-bound`.
-- The induction (`Algebra.SchwartzZippel.Grid.Lift.lifted`) needs only a decidable predicate N
-- ("f vanishes") and a univariate bound for N on S; the domain instance takes
-- N = (_≈ 0#). `Algebra.GaloisSchwartzZippel` takes N(a) = (φ a ≈ 0).
-- References: Schwartz, J. ACM 27 (1980) Lemma 1; Zippel, EUROSAM 1979;
-- this is the grid (per-variable degree) form. Reuses
-- `Polynomial.Roots.IntegralDomain.roots-bound` and the list totals of
-- `Probability.Finite` (restated at any level).
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
module Algebra.SchwartzZippel {c ℓ} (R : CommutativeRing c ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (no-zero-divisors : ∀ a b → CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.0# R) →
     CommutativeRing._≈_ R a (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R b (CommutativeRing.0# R)) where

open import Data.Empty using (⊥)
open CommutativeRing R using (_≈_)
import Polynomial.Roots R as Roots

open import Algebra.SchwartzZippel.FromRoots R _≈?_ (λ a b → a ≈ b → ⊥)
  (Roots.IntegralDomain.roots-bound no-zero-divisors) public
