{-# OPTIONS --safe --without-K #-}
-- ℓ¹ distance between uniform laws on two subsets.
--
-- For S, T ⊆ Fin n and weights α·1_S, β·1_T with 0 ≤ α ≤ β,
--   Σᵢ |α[i ∈ S] − β[i ∈ T]| = (β − α)·|S∩T| + α·|S∖T| + β·|T∖S|
--                                                       (`step-distance`).
-- With α = 1/|S|, β = 1/|T| (so |S| ≥ |T|), given as α·|S| = 1, β·|T| = 1:
--   ‖U_S − U_T‖₁ = 2 − 2·|S∩T|/|S| = 2(1 − |S∩T|/max(|S|, |T|))
--                                                       (`uniform-distance`).
-- Source: TauCeti `Probability/Distributions/Uniform/Finite/TotalVariation.lean`,
-- `MeasureTheory.tvDist_uniformOn_coe_finset` (unhalved L1; constructive
-- counterpart with explicit weights). `Probability.Distance.distance` is
-- the ℓ¹ distance used here.
module Rational.UniformDistance where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; ∣_∣; _+_; _*_; _-_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Rational using (sum; indicator; sum-indicator; count; ofℕ; sum-cong-≋)
open import Probability.Distance using (distance)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (∑-distrib-+; *-distribˡ-sum)

module _ {n} (S T : Fin n → Bool) where

  both onlyS onlyT : ℕ
  both = count (λ i → S i ∧ T i)
  onlyS = count (λ i → S i ∧ not (T i))
  onlyT = count (λ i → not (S i) ∧ T i)

  private
    abs-pos : ∀ {x} → 0ℚ ≤ x → ∣ x ∣ ≡ x
    abs-pos = QP.0≤p⇒∣p∣≡p

    -- α ≤ β ⇒ 0 ≤ β − α.
    sub-nonneg : ∀ {α β} → α ≤ β → 0ℚ ≤ β - α
    sub-nonneg {α} {β} α≤β = P.subst (_≤ β - α) (QP.+-inverseʳ α) (QP.+-monoˡ-≤ (ℚ.- α) α≤β)

    pointwise : ∀ α β → 0ℚ ≤ α → α ≤ β → ∀ s t →
      ∣ α * indicator s - β * indicator t ∣
        ≡ (β - α) * indicator (s ∧ t) + α * indicator (s ∧ not t) + β * indicator (not s ∧ t)
    pointwise α β α≥0 α≤β true true = trans (trans (sym (QP.∣-p∣≡∣p∣ _)) (cong ∣_∣ (e₁ α β))) (trans (abs-pos (sub-nonneg α≤β)) (e₂ α β))
      where
      e₁ : ∀ α β → ℚ.- (α * 1ℚ - β * 1ℚ) ≡ β - α
      e₁ = solve-∀
      e₂ : ∀ α β → β - α ≡ (β - α) * 1ℚ + α * 0ℚ + β * 0ℚ
      e₂ = solve-∀
    pointwise α β α≥0 α≤β true false = trans (cong ∣_∣ (e α β)) (trans (abs-pos α≥0) (e′ α β))
      where
      e : ∀ α β → α * 1ℚ - β * 0ℚ ≡ α
      e = solve-∀
      e′ : ∀ α β → α ≡ (β - α) * 0ℚ + α * 1ℚ + β * 0ℚ
      e′ = solve-∀
    pointwise α β α≥0 α≤β false true = trans (trans (sym (QP.∣-p∣≡∣p∣ _)) (cong ∣_∣ (e α β))) (trans (abs-pos (QP.≤-trans α≥0 α≤β)) (e′ α β))
      where
      e : ∀ α β → ℚ.- (α * 0ℚ - β * 1ℚ) ≡ β
      e = solve-∀
      e′ : ∀ α β → β ≡ (β - α) * 0ℚ + α * 0ℚ + β * 1ℚ
      e′ = solve-∀
    pointwise α β α≥0 α≤β false false = e α β
      where
      e : ∀ α β → ∣ α * 0ℚ - β * 0ℚ ∣ ≡ (β - α) * 0ℚ + α * 0ℚ + β * 0ℚ
      e α β = trans (cong ∣_∣ (e₀ α β)) (e₀′ α β)
        where
        e₀ : ∀ α β → α * 0ℚ - β * 0ℚ ≡ 0ℚ
        e₀ = solve-∀
        e₀′ : ∀ α β → ∣ 0ℚ ∣ ≡ (β - α) * 0ℚ + α * 0ℚ + β * 0ℚ
        e₀′ α β = sym (e₁′ α β)
          where
          e₁′ : ∀ α β → (β - α) * 0ℚ + α * 0ℚ + β * 0ℚ ≡ 0ℚ
          e₁′ = solve-∀

    -- Σ (x·aᵢ + y·bᵢ + z·cᵢ) = x·Σa + y·Σb + z·Σc.
    linear : ∀ x y z (a b c : Fin n → ℚ) →
      sum (λ i → x * a i + y * b i + z * c i) ≡ x * sum a + y * sum b + z * sum c
    linear x y z a b c = trans (∑-distrib-+ {n} (λ i → x * a i + y * b i) (λ i → z * c i))
      (cong₂ _+_ (trans (∑-distrib-+ {n} (λ i → x * a i) (λ i → y * b i))
        (cong₂ _+_ (sym (*-distribˡ-sum {n} x a)) (sym (*-distribˡ-sum {n} y b)))) (sym (*-distribˡ-sum {n} z c)))

  step-distance : ∀ α β → 0ℚ ≤ α → α ≤ β →
    distance (λ i → α * indicator (S i)) (λ i → β * indicator (T i))
      ≡ (β - α) * ofℕ both + α * ofℕ onlyS + β * ofℕ onlyT
  step-distance α β α≥0 α≤β = trans (sum-cong-≋ {n} (λ i → pointwise α β α≥0 α≤β (S i) (T i)))
    (trans (linear (β - α) α β _ _ _)
      (cong₂ _+_ (cong₂ _+_ (cong ((β - α) *_) (sum-indicator {n} _)) (cong (α *_) (sum-indicator {n} _))) (cong (β *_) (sum-indicator {n} _))))

  -- α = 1/|S| ≤ β = 1/|T|: ‖U_S − U_T‖₁ = 2 − 2·|S∩T|/|S|.
  uniform-distance : ∀ α β → 0ℚ ≤ α → α ≤ β →
    α * (ofℕ both + ofℕ onlyS) ≡ 1ℚ → β * (ofℕ both + ofℕ onlyT) ≡ 1ℚ →
    distance (λ i → α * indicator (S i)) (λ i → β * indicator (T i))
      ≡ (1ℚ + 1ℚ) - (1ℚ + 1ℚ) * (α * ofℕ both)
  uniform-distance α β α≥0 α≤β |S| |T| = trans (step-distance α β α≥0 α≤β)
    (trans (regroup α β (ofℕ both) (ofℕ onlyS) (ofℕ onlyT))
      (cong₂ (λ x y → x + y - (1ℚ + 1ℚ) * (α * ofℕ both)) |S| |T|))
    where
    regroup : ∀ α β b s t → (β - α) * b + α * s + β * t ≡ α * (b + s) + β * (b + t) - (1ℚ + 1ℚ) * (α * b)
    regroup = solve-∀
