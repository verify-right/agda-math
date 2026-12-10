{-# OPTIONS --safe --without-K #-}
-- Reindexing a uniform component by a bijection that may depend on the
-- history: for permutations τ_z of Fin N (one for each z ∈ Fin M) and any
-- weights w on histories,
--
--   Σ_z w(z) Σ_u f(z, τ_z(u)) = Σ_z w(z) Σ_u f(z, u)       (`reindex`).
--
-- With w the law of a history Z and u uniform and independent of Z, the
-- pairs (Z, τ_Z(U)) and (Z, U) have the same distribution: take f the
-- indicator of an event. The proof applies permutation invariance of
-- finite sums (stdlib `sum-permute`) inside each fibre.
-- Source: ePrint 2025/1332, Sections 2–3 (re-randomized masks).
open import Algebra.Bundles using (CommutativeSemiring)
module Combinatorics.FibreReindexing {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_)
open import Algebra.Properties.Semiring.Sum semiring using (sum)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM

reindex : ∀ {M N} (w : Fin M → Carrier) (τ : Fin M → Permutation′ N) (f : Fin M → Fin N → Carrier) →
  sum (λ z → w z * sum (λ u → f z (τ z ⟨$⟩ʳ u))) ≈ sum (λ z → w z * sum (λ u → f z u))
reindex {M} {N} w τ f = CM.sum-cong-≋ {M} {λ z → w z * sum (λ u → f z (τ z ⟨$⟩ʳ u))} {λ z → w z * sum (λ u → f z u)}
  (λ z → *-congˡ (sym (CM.sum-permute (f z) (τ z))))
