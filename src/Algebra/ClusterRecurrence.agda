{-# OPTIONS --safe --without-K #-}
-- Comparison for the cluster-expansion recurrence.
--
-- Let S_j be the binomial moments E[C(X, j)] of an edge count X and D_s ≥ 0
-- the connected-cluster weights. The rooted component decomposition gives
--   j·S_j ≤ Σ_{s=1}^{j} s·D_s·S_{j−s}       (j ≥ 1)              (`Rooted`):
-- in Σ_{|F| = j} Σ_{e ∈ F} q(F), split F into the component C of e (a
-- connected s-set with a marked edge) and the rest F′ (a (j − s)-set),
-- with q(F) ≤ q(C)·q(F′) on the slice (`Combinatorics.SliceCorrelation`).
-- If c satisfies the reverse inequality with c_0 ≥ S_0,
--   Σ_{s=1}^{j} s·D_s·c_{j−s} ≤ j·c_j                               (`Super`),
-- then S_j ≤ c_j for every j (`comparison`), by strong induction and
-- cancelling the positive factor j. The coefficients of
-- exp(Σ_s D_s zˢ), defined by j·c_j = Σ_s s·D_s·c_{j−s} and c_0 = 1, satisfy
-- `Super` with equality, so E[C(X, j)] ≤ [zʲ] exp(Σ_s D_s zˢ), and
-- Pr[X ≥ T] ≤ c_j / C(T, j) by agda-probability
-- `Probability.FactorialMoments.factorial-markov`.
-- For hypergraph edge counts with a submultiplicative weight q, `Rooted`
-- is proved in `Combinatorics.ClusterRooted.rooted` (components of the
-- edge-intersection graph).
-- Source: Harel, Mousset, Samotij, arXiv:1904.08212v2, Lemma 8.5 (finite
--   fixed-weight version, HQC seed-free report §4).
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Algebra.ClusterRecurrence {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
import Data.Nat.Properties as NP
open import Algebra.RangeSum semiring using (sum)
open import Algebra.Properties.Semiring.Mult semiring using (_×_)

-- n·1.
ι : ℕ → Carrier
ι n = n × 1#

-- Σ_{s=1}^{j} s·D_s·f(j − s), written with s = i + 1.
cluster : (ℕ → Carrier) → (ℕ → Carrier) → ℕ → Carrier
cluster D f j = sum j (λ i → ι (suc i) * D (suc i) * f (j ∸ suc i))

module _ (D S cc : ℕ → Carrier)
  (D-nonneg : ∀ s → 0# ≤ D s)
  (cancel : ∀ j {x y} → ι (suc j) * x ≤ ι (suc j) * y → x ≤ y)
  (ι-nonneg : ∀ n → 0# ≤ ι n) where

  Rooted : Set ℓ′
  Rooted = ∀ j → ι (suc j) * S (suc j) ≤ cluster D S (suc j)

  Super : Set ℓ′
  Super = ∀ j → cluster D cc (suc j) ≤ ι (suc j) * cc (suc j)

  private
    mul-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
    mul-nonneg {x} hx hy = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg hx hy)

    sum-mono< : ∀ n {f g : ℕ → Carrier} → (∀ i → i ℕ.< n → f i ≤ g i) → sum n f ≤ sum n g
    sum-mono< zero h = ≤-refl
    sum-mono< (suc n) h = +-mono (h 0 (ℕ.s≤s ℕ.z≤n)) (sum-mono< n (λ i i<n → h (suc i) (ℕ.s≤s i<n)))

    -- If S_k ≤ c_k for k < j then the cluster sums compare.
    cluster-mono : ∀ j → (∀ k → k ℕ.< j → S k ≤ cc k) → cluster D S j ≤ cluster D cc j
    cluster-mono j below = sum-mono< j (λ i i<j → *-mono-nonneg (mul-nonneg (ι-nonneg (suc i)) (D-nonneg (suc i)))
      (below (j ∸ suc i) (lt j i i<j)))
      where
      lt : ∀ j i → i ℕ.< j → j ∸ suc i ℕ.< j
      lt (suc j′) i _ = ℕ.s≤s (NP.m∸n≤m j′ i)

    -- Strong induction: S_k ≤ c_k for all k ≤ j.
    upto : S 0 ≤ cc 0 → Rooted → Super → ∀ j k → k ℕ.≤ j → S k ≤ cc k
    upto base rooted super zero zero _ = base
    upto base rooted super (suc j) zero _ = base
    upto base rooted super (suc j) (suc k) (ℕ.s≤s k≤j) =
      cancel k (≤-trans (rooted k) (≤-trans (cluster-mono (suc k) (λ m m<k → upto base rooted super j m (NP.≤-trans (NP.<⇒≤pred m<k) k≤j))) (super k)))

  comparison : S 0 ≤ cc 0 → Rooted → Super → ∀ j → S j ≤ cc j
  comparison base rooted super j = upto base rooted super j j NP.≤-refl

  -- Bounded form: hypotheses only for j < J give S_k ≤ c_k for k ≤ J.
  comparison-upto : ∀ J → S 0 ≤ cc 0 →
    (∀ j → suc j ℕ.≤ J → ι (suc j) * S (suc j) ≤ cluster D S (suc j)) →
    (∀ j → suc j ℕ.≤ J → cluster D cc (suc j) ≤ ι (suc j) * cc (suc j)) →
    ∀ k → k ℕ.≤ J → S k ≤ cc k
  comparison-upto J base rooted super = go J NP.≤-refl
    where
    go : ∀ j → j ℕ.≤ J → ∀ k → k ℕ.≤ j → S k ≤ cc k
    go zero _ zero _ = base
    go (suc j) _ zero _ = base
    go (suc j) j≤J (suc k) (ℕ.s≤s k≤j) =
      cancel k (≤-trans (rooted k k+1≤J) (≤-trans (cluster-mono (suc k) (λ m m<k → go j (NP.≤-trans (NP.n≤1+n j) j≤J) m (NP.≤-trans (NP.<⇒≤pred m<k) k≤j))) (super k k+1≤J)))
      where k+1≤J = NP.≤-trans (ℕ.s≤s k≤j) j≤J
