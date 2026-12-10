{-# OPTIONS --safe --without-K #-}
-- Multivariate polynomial majorants with signed moment intervals.
--
-- Outcomes ω ∈ Fin m carry weights μ(ω) ≥ 0; T maps outcomes to features
-- in any type D; B is an event. Basis functions φ_j : D → R (j < J), for
-- instance products of binomial coefficients of several counts, have
-- moments x_j = Σ_ω μ(ω)·φ_j(T ω), enclosed as lo_j ≤ x_j ≤ hi_j. If
--   d·[B ω] ≤ Σ_j a_j·φ_j(T ω)      for every outcome     (`Pointwise`),
-- with coefficients a_j of either sign, then (`majorant-sound`)
--   d·Σ_ω μ(ω)[B ω] ≤ Σ_j high(a_j, lo_j, hi_j),
-- where high takes hi_j for a_j ≥ 0 and lo_j for a_j < 0
-- (`Certificate.IntervalSum`). Proof: multiply the pointwise inequality by
-- μ(ω) ≥ 0, sum, swap the finite sums, and apply
-- `IntervalSum.combination-sound` with scale 1.
-- The pointwise hypothesis can be checked on a finite feature domain: if
-- B ω implies b (T ω) and d·[b t] ≤ Σ_j a_j φ_j(t) for every t ∈ Fin D,
-- the hypothesis holds (`from-domain`). Weights need not be normalised.
-- Soundness only: no claim that a sharp certificate exists.
-- Source: D. Bertsimas, I. Popescu, Optimal inequalities in probability
--   theory: a convex optimization approach, SIAM J. Optim. 15(3) (2005),
--   Section 2 (finite constructive specialization); univariate version in
--   agda-probability `Probability.Majorant`.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary.Decidable.Core using (Dec)
open import Probability.Order using (Ordered)
module Certificate.MomentMajorant {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′)
  (_≤?_ : ∀ x y → Dec (Ordered._≤_ O x y))
  (total : ∀ x y → Ordered._≤_ O x y ⊎ Ordered._≤_ O y x) where

open CommutativeRing R hiding (zero)
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Product.Base using (proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum; ∑-comm)
open import Certificate.IntervalSum R O _≤?_ using (Enclosed; high; combination-sound)
open import Ring.IntegerSolver R using (solve; _:*_; _:=_)

[_] : Bool → Carrier
[ b ] = if b then 1# else 0#

module _ {m J : ℕ} {D : Set} (μ : Fin m → Carrier) (μ-nonneg : ∀ ω → 0# ≤ μ ω)
  (T : Fin m → D) (B : Fin m → Bool) (φ : Fin J → D → Carrier) where

  moment : Fin J → Carrier
  moment j = sum (λ ω → μ ω * φ j (T ω))

  Pointwise : Carrier → (Fin J → Carrier) → Set ℓ′
  Pointwise d a = ∀ ω → d * [ B ω ] ≤ sum (λ j → a j * φ j (T ω))

  majorant-sound : (d : Carrier) (a lo hi : Fin J → Carrier) → Pointwise d a →
    (∀ j → Enclosed 1# (moment j) (lo j) (hi j)) →
    d * sum (λ ω → μ ω * [ B ω ]) ≤ sum (λ j → high (a j) (lo j) (hi j))
  majorant-sound d a lo hi point enc = ≤-trans (≤-reflexive (trans (*-distribˡ-sum {m} d (λ ω → μ ω * [ B ω ]))
      (sum-cong-≋ {m} (λ ω → solve 3 (λ d u b → d :* (u :* b) := u :* (d :* b)) refl d (μ ω) [ B ω ]))))
    (≤-trans (sum-mono {m} (λ ω → *-mono-nonneg (μ-nonneg ω) (point ω)))
      (≤-trans (≤-reflexive swap) (proj₂ (combination-sound total 1# a moment lo hi enc))))
    where
    swap : sum (λ ω → μ ω * sum (λ j → a j * φ j (T ω))) ≈ 1# * sum (λ j → a j * moment j)
    swap = trans (sum-cong-≋ {m} (λ ω → *-distribˡ-sum (μ ω) (λ j → a j * φ j (T ω))))
      (trans (∑-comm {m} {J} (λ ω j → μ ω * (a j * φ j (T ω))))
        (trans (sum-cong-≋ {J} (λ j → trans (sum-cong-≋ {m} (λ ω → solve 3 (λ u a f → u :* (a :* f) := a :* (u :* f)) refl (μ ω) (a j) (φ j (T ω))))
          (sym (*-distribˡ-sum {m} (a j) (λ ω → μ ω * φ j (T ω))))))
          (sym (*-identityˡ _))))

-- Checking the pointwise hypothesis on a finite feature domain.
module _ {m J E : ℕ} (T : Fin m → Fin E) (B : Fin m → Bool) (b : Fin E → Bool)
  (φ : Fin J → Fin E → Carrier) where

  from-domain : (d : Carrier) (a : Fin J → Carrier) → 0# ≤ d →
    (∀ ω → B ω ≡ true → b (T ω) ≡ true) →
    (∀ t → d * [ b t ] ≤ sum (λ j → a j * φ j t)) →
    ∀ ω → d * [ B ω ] ≤ sum (λ j → a j * φ j (T ω))
  from-domain d a d≥0 implies domain ω with B ω in eB
  ... | true = ≤-trans (≤-reflexive (*-congˡ (reflexive (P.cong [_] (P.sym (implies ω eB)))))) (domain (T ω))
  ... | false = ≤-trans (*-mono-nonneg d≥0 (ind-nonneg (b (T ω)))) (domain (T ω))
    where
    ind-nonneg : ∀ c → [ false ] ≤ [ c ]
    ind-nonneg true = 0≤1
    ind-nonneg false = ≤-refl
