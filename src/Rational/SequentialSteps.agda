{-# OPTIONS --safe --without-K #-}
-- Statistical distance of t-step sequential experiments.
--
-- A sequence of stages (`Steps`) has, at stage i, a kernel K_i on the
-- flattened history of the first i stages for the left experiment and L_i
-- for the right one, together with a coupling D_i(h) of K_i(h) and L_i(h)
-- at every history h. The left law after all stages is
--   P_{i+1}(h, t) = P_i(h)·K_i(h, t)      (`evolveˡ`, histories flattened),
-- and likewise for the right law with L_i. Given a coupling C₀ of the
-- initial laws,
--   SD(P_t, Q_t) ≤ Pr_{C₀}[disagree] + Σ_{i<t} E_{h∼P_i} δ_i(h)    (`steps-bound`)
-- where δ_i(h) = Pr_{D_i(h)}[t ≠ t′] and `cost` is the sum on the right.
-- The left law, not the right one, weights the local disagreements, and no
-- independence between stages is used.
-- This is the iteration of `Rational.SequentialCoupling.mismatch-bound`:
-- the glued coupling `flat` of one stage is the initial coupling of the next.
-- Source: ePrint 2026/2880, Theorem 1 and Appendix D.1; T. Lindvall,
--   Lectures on the Coupling Method, Wiley, 1992, Chapter I.
module Rational.SequentialSteps where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; remQuot)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _+_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.Rational
open import Probability.Distance using (Coupling; joint; SD; coupling-bound; differ)
open import Data.Rational.Base using (_*_)
open import Rational.SequentialCoupling using (flat; flat-mismatch; mismatch-bound; δ-nonneg)

-- One stage: kernels from histories Fin n to outcomes Fin m on both sides.
record Stage (n m : ℕ) : Set where
  field
    K L : Matrix n m
    K-total : ∀ s → sum (K s) ≡ 1ℚ
    L-total : ∀ s → sum (L s) ≡ 1ℚ
    K-nonneg : ∀ s t → 0ℚ ≤ K s t
    L-nonneg : ∀ s t → 0ℚ ≤ L s t
    D : ∀ s → Coupling (K s) (L s)

data Steps : ℕ → Set where
  done : ∀ {n} → Steps n
  next : ∀ {n} m → Stage n m → Steps (n ℕ.* m) → Steps n

-- The number of flattened histories after all stages.
final : ∀ {n} → Steps n → ℕ
final {n} done = n
final (next m st S) = final S

-- (h, t) ↦ P(h)·K(h, t) on Fin (n·m).
extend : ∀ {n m} → Weights n → Matrix n m → Weights (n ℕ.* m)
extend {n} {m} p K k = p (proj₁ (remQuot {n} m k)) * K (proj₁ (remQuot {n} m k)) (proj₂ (remQuot {n} m k))

evolveˡ evolveʳ : ∀ {n} → Weights n → (S : Steps n) → Weights (final S)
evolveˡ p done = p
evolveˡ p (next m st S) = evolveˡ (extend p (Stage.K st)) S
evolveʳ p done = p
evolveʳ p (next m st S) = evolveʳ (extend p (Stage.L st)) S

-- Σ_i E_{h∼P_i} δ_i(h), with P_i the left law before stage i.
cost : ∀ {n} → Weights n → Steps n → ℚ
cost p done = 0ℚ
cost p (next m st S) = sum (λ s → p s * E₂ (joint (Stage.D st s)) differ) + cost (extend p (Stage.K st)) S

-- Each stage glues the previous coupling with the stage couplings.
steps-coupling : ∀ {n} {p q : Weights n} (C₀ : Coupling p q) (S : Steps n) →
  Σ (Coupling (evolveˡ p S) (evolveʳ q S)) λ C → E₂ (joint C) differ ≤ E₂ (joint C₀) differ + cost p S
steps-coupling C₀ done = C₀ , QP.≤-reflexive (sym (QP.+-identityʳ _))
steps-coupling {p = p} C₀ (next m st S) with steps-coupling C₁ S
  where C₁ = flat C₀ (Stage.D st) (Stage.K-total st) (Stage.L-total st) (Stage.K-nonneg st) (Stage.L-nonneg st)
... | C , h = C , QP.≤-trans h (QP.≤-trans (QP.+-monoˡ-≤ c′ step) (QP.≤-reflexive (QP.+-assoc M₀ c₁ c′)))
  where
  M₀ = E₂ (joint C₀) differ
  c₁ = sum (λ s → p s * E₂ (joint (Stage.D st s)) differ)
  c′ = cost (extend p (Stage.K st)) S
  step : E₂ (joint (flat C₀ (Stage.D st) (Stage.K-total st) (Stage.L-total st) (Stage.K-nonneg st) (Stage.L-nonneg st))) differ ≤ M₀ + c₁
  step = QP.≤-trans (QP.≤-reflexive (flat-mismatch C₀ (Stage.D st) (Stage.K-total st) (Stage.L-total st) (Stage.K-nonneg st) (Stage.L-nonneg st)))
    (mismatch-bound C₀ (Stage.D st) (Stage.K-total st) (Stage.L-total st) (Stage.K-nonneg st) (Stage.L-nonneg st)
      (δ-nonneg C₀ (Stage.D st) (Stage.K-total st) (Stage.L-total st) (Stage.K-nonneg st) (Stage.L-nonneg st)))

-- The t-step bound.
steps-bound : ∀ {n} {p q : Weights n} (C₀ : Coupling p q) (S : Steps n) →
  SD (evolveˡ p S) (evolveʳ q S) ≤ E₂ (joint C₀) differ + cost p S
steps-bound C₀ S = QP.≤-trans (coupling-bound (proj₁ (steps-coupling C₀ S))) (proj₂ (steps-coupling C₀ S))
