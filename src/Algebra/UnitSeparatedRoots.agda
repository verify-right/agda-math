{-# OPTIONS --safe --without-K #-}
-- Schwartz–Zippel on unit-separated grids over any commutative ring.
--
-- `Algebra.SchwartzZippel.FromRoots` needs only a univariate root bound for
-- a separation relation. `Algebra.UnitRoots.roots-bound` supplies it for
-- Sep = "the difference is a unit (with a given inverse)", so for a
-- commutative ring R with decidable equality, a list S of unit-separated
-- points and a polynomial f ≠ 0 with degree ≤ d in each of k variables,
--     s · #{x ∈ Sᵏ : f(x) = 0} ≤ k·d·sᵏ.
-- No zero-divisor hypothesis; f ≠ 0 means some coefficient is nonzero, so
-- f may vanish modulo the residue characteristic (compare
-- `Algebra.GaloisSchwartzZippel`, which requires φ(f) ≠ 0).
-- Independent adaptation: the induction is that of the domain case.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
module Algebra.UnitSeparatedRoots {c ℓ} (R : CommutativeRing c ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R)) where

import Algebra.UnitRoots R as U

open import Algebra.SchwartzZippel.FromRoots R _≈?_ U.UnitDiff U.roots-bound public
