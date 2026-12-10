{-# OPTIONS --safe --without-K #-}
-- The alternating Gaussian sum: in any commutative ring,
--
--   Σ_{k≤m} (−1)^k q^(k(k−1)/2) [m, k] = 1 if m = 0, and 0 if m > 0.
--
-- Put X = −1 in the q-binomial theorem: (1 − 1)(1 − q)⋯(1 − q^(m−1)) has the
-- factor 1 − 1 = 0 when m > 0. Read over F_q, with [m, k] counting the
-- k-dimensional subspaces of an m-dimensional space, this says that
-- μ(U) = (−1)^(dim U) q^(dim U choose 2) is the Möbius function of the
-- subspace lattice from 0: Σ_{U ≤ W} μ(U) = [W = 0]. The counting step is
-- `LinearAlgebra.ReducedEchelon.Count`.
-- Reference: R. P. Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed.,
--   CUP 2012, Example 3.10.2 (Möbius function of the subspace lattice).
-- Related: grh (lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207),
--   grh/src/Lib/General/Combinatorics.lean, `New.q_binomial_submodule` at X = 1.
open import Algebra.Bundles using (CommutativeRing)
module Combinatorics.QBinomialAlternating {c ℓ} (R : CommutativeRing c ℓ) (q : CommutativeRing.Carrier R) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.Reasoning.Setoid setoid
open import Combinatorics.QBinomial commutativeSemiring q

alternating : ℕ → Carrier
alternating m = expansion m (- 1#)

alternating-zero : alternating zero ≈ 1#
alternating-zero = trans (sym (q-binomial zero (- 1#))) refl

alternating-suc : ∀ m → alternating (suc m) ≈ 0#
alternating-suc m = begin
  expansion (suc m) (- 1#)
    ≈⟨ q-binomial (suc m) (- 1#) ⟨
  (1# + 1# * - 1#) * product m (λ l → 1# + q ^ suc l * - 1#)
    ≈⟨ *-congʳ (trans (+-congˡ (*-identityˡ _)) (-‿inverseʳ 1#)) ⟩
  0# * product m (λ l → 1# + q ^ suc l * - 1#)
    ≈⟨ zeroˡ _ ⟩
  0# ∎
  where open import Algebra.Properties.Semiring.Exp semiring using (_^_)
