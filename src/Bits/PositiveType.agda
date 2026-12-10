{-# OPTIONS --safe --without-K #-}
-- Functions of positive type on 𝔽₂ⁿ (Bochner's theorem, finite form).
--
-- For f, c : 𝔽₂ⁿ → R the quadratic form Q_f(c) = Σ_{x,y} c(x)c(y)f(x ⊕ y)
-- is diagonalized by the Walsh transform:
--   2ⁿ · Q_f(c) = Σ_u W f(u) · (W c(u))²                  (`quadratic-form`),
-- from Plancherel and W(c ⋆ f) = W c · W f (`Bits.Walsh`). Over an ordered
-- commutative ring in which squares are nonnegative, a function with
-- nonnegative Walsh spectrum is of positive type: 0 ≤ 2ⁿ·Q_f(c) for every
-- c (`positive-type`). The spectrum is the explicit certificate.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/New/Spanning/SecondMoment/PositiveType.lean (functions of
--   positive type on finite groups, defined there by inner products;
--   related result, here the Fourier certificate on 𝔽₂ⁿ).
-- Reference: W. Rudin, Fourier Analysis on Groups, Interscience, 1962,
--   §1.4.3 (Bochner's theorem; positive-definite functions have
--   nonnegative Fourier transform). For 𝔽₂ⁿ: R. O'Donnell, Analysis of
--   Boolean Functions, 2014, §1.4 (convolution and Plancherel).
open import Algebra.Bundles using (CommutativeRing)
module Bits.PositiveType {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc)
import Probability.Order
open import Data.Vec.Base using (_∷_)
open import Data.Bool.Base using (true; false)
open import Relation.Binary.Reasoning.Setoid setoid
open import Bits.Walsh R
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

-- Q_f(c) = Σ_x c(x) Σ_y c(y) f(x ⊕ y).
quadratic : ∀ {n} → (Bits n → Carrier) → (Bits n → Carrier) → Carrier
quadratic f c = Σ (λ x → c x * (c ⋆ f) x)

quadratic-form : ∀ {n} (f c : Bits n → Carrier) → pow2 n * quadratic f c ≈ Σ (λ u → W f u * (W c u * W c u))
quadratic-form {n} f c = begin
  pow2 n * quadratic f c               ≈⟨ plancherel c (c ⋆ f) ⟨
  Σ (λ u → W c u * W (c ⋆ f) u)         ≈⟨ Σ-cong {n} (λ u → *-congˡ (convolution c f u)) ⟩
  Σ (λ u → W c u * (W c u * W f u))     ≈⟨ Σ-cong {n} (λ u → solve 2 (λ a b → a :* (a :* b) := b :* (a :* a)) refl (W c u) (W f u)) ⟩
  Σ (λ u → W f u * (W c u * W c u))     ∎

module Ordered {ℓ′} (O : Probability.Order.Ordered commutativeSemiring ℓ′)
  (square-nonneg : ∀ x → Probability.Order.Ordered._≤_ O 0# (x * x)) where
  open Probability.Order.Ordered O

  private
    Σ-nonneg : ∀ {n} {g : Bits n → Carrier} → (∀ x → 0# ≤ g x) → 0# ≤ Σ g
    Σ-nonneg {zero} h = h _
    Σ-nonneg {suc n} {g} h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#)))
      (+-mono (Σ-nonneg {n} {λ x → g (false ∷ x)} (λ x → h _)) (Σ-nonneg {n} {λ x → g (true ∷ x)} (λ x → h _)))

  positive-type : ∀ {n} (f : Bits n → Carrier) → (∀ u → 0# ≤ W f u) → ∀ c → 0# ≤ pow2 n * quadratic f c
  positive-type f spectrum c = ≤-trans
    (Σ-nonneg (λ u → ≤-trans (≤-reflexive (sym (zeroʳ (W f u)))) (*-mono-nonneg (spectrum u) (square-nonneg (W c u)))))
    (≤-reflexive (sym (quadratic-form f c)))
