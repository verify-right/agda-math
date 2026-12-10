{-# OPTIONS --safe --without-K #-}
-- Posteriors under randomized observations.
--
-- An input u ∈ Fin N has prior weight P u; independent auxiliary
-- randomness ρ ∈ Fin K has weight μ ρ; the observed history is H u ρ.
-- For a fixed history h, the likelihood of u is
--   ℓ u = Σ_ρ μ ρ·[H u ρ = h],
-- and the joint weight of (u, h) factors as P u·ℓ u (`joint-factor`), so
-- the posterior of u given h is P u·ℓ u / Σ_v P v·ℓ v (Bayes; agda-
-- probability `Probability.Conditional.bayes`, `given-mul`).
-- If P is uniform and ℓ is a constant c on a set S and 0 off S, the joint
-- weight is p·c on S and 0 elsewhere (`uniform-on`): the posterior is
-- uniform on S. Positive constant likelihood on S is the hypothesis;
-- reachability of h alone does not give it. A deterministic observation is
-- the case K = 1, μ = 1, where ℓ u = [H u = h] and the posterior is uniform
-- on the fibre (agda-probability `uniform-given-count`).
-- Source: ePrint 2026/2880, Theorem 1 (hiding) and Appendix D.1.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
module Combinatorics.LikelihoodPosterior {c ℓ} (R : CommutativeSemiring c ℓ)
  {N K M : ℕ} (P : Fin N → CommutativeSemiring.Carrier R) (μ : Fin K → CommutativeSemiring.Carrier R)
  (H : Fin N → Fin K → Fin M) (h : Fin M) where

open CommutativeSemiring R
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (does)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Ring.NaturalSolver R using (solve; _:=_; _:*_)

[_] : Bool → Carrier
[ b ] = if b then 1# else 0#

seen : Fin N → Fin K → Carrier
seen u ρ = [ does (H u ρ ≟ h) ]

likelihood : Fin N → Carrier
likelihood u = sum {K} (λ ρ → μ ρ * seen u ρ)

joint : Fin N → Carrier
joint u = sum {K} (λ ρ → P u * μ ρ * seen u ρ)

joint-factor : ∀ u → joint u ≈ P u * likelihood u
joint-factor u = trans (sum-cong-≋ {K} (λ ρ → *-assoc (P u) (μ ρ) (seen u ρ))) (sym (*-distribˡ-sum {K} (P u) (λ ρ → μ ρ * seen u ρ)))

-- Uniform prior and likelihood constant on S: the joint weight is constant on S.
uniform-on : ∀ (p c : Carrier) (S : Fin N → Bool) → (∀ u → P u ≈ p) → (∀ u → likelihood u ≈ c * [ S u ]) →
  ∀ u → joint u ≈ (p * c) * [ S u ]
uniform-on p c S P≈ ℓ≈ u = trans (joint-factor u) (trans (*-cong (P≈ u) (ℓ≈ u))
  (solve 3 (λ p c s → p :* (c :* s) := (p :* c) :* s) refl p c [ S u ]))

