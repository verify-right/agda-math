{-# OPTIONS --safe --without-K #-}
-- Walsh–Hadamard transform under translation and modulation.
--
-- For f : 𝔽₂ⁿ → R and r, v ∈ 𝔽₂ⁿ:
--   * W(x ↦ f(x ⊕ r))(u) = χ_u(r) · W f(u)          (`shift`);
--   * W(x ↦ χ_v(x) · f(x))(u) = W f(u ⊕ v)          (`modulation`).
-- Hence translating the input of a Boolean function only changes the signs
-- of its Walsh coefficients, and adding a linear function permutes them;
-- both preserve the multiset of absolute values (so nonlinearity and
-- bentness are invariant under affine shifts of input and output).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/Combinatorics/BooleanFunction/AffinePullback.lean,
--   `chi_affineMap`, `fourierCoeff_comp_affineMap` (specialization to the
--   translation part x ↦ x + r of an affine map; the linear part is not
--   ported).
-- Reference: C. Carlet, Boolean Functions for Cryptography and Coding
-- Theory, Cambridge University Press (2021), §2.3.
open import Algebra.Bundles using (CommutativeRing)
module Bits.WalshShift {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Relation.Binary.PropositionalEquality as P using ()
open import Relation.Binary.Reasoning.Setoid setoid
open import Bits.Walsh R

shift : ∀ {n} (f : Bits n → Carrier) r u → W (λ x → f (x ⊕ r)) u ≈ χ u r * W f u
shift {n} f r u = begin
  Σ (λ x → χ u x * f (x ⊕ r))
    ≈⟨ Σ-cong {n} (λ x → *-congʳ (reflexive (P.cong (χ u) (P.sym (⊕-cancel x r))))) ⟩
  Σ (λ x → χ u ((x ⊕ r) ⊕ r) * f (x ⊕ r))
    ≈⟨ Σ-translate (λ y → χ u (y ⊕ r) * f y) r ⟩
  Σ (λ y → χ u (y ⊕ r) * f y)
    ≈⟨ Σ-cong {n} (λ y → trans (*-congʳ (trans (χ-⊕ u y r) (*-comm _ _))) (*-assoc _ _ _)) ⟩
  Σ (λ y → χ u r * (χ u y * f y))
    ≈⟨ Σ-*ˡ {n} _ _ ⟩
  χ u r * W f u  ∎

modulation : ∀ {n} (f : Bits n → Carrier) v u → W (λ x → χ v x * f x) u ≈ W f (u ⊕ v)
modulation {n} f v u = Σ-cong {n} λ x → begin
  χ u x * (χ v x * f x)     ≈⟨ *-assoc _ _ _ ⟨
  (χ u x * χ v x) * f x     ≈⟨ *-congʳ (*-cong (χ-comm u x) (χ-comm v x)) ⟩
  (χ x u * χ x v) * f x     ≈⟨ *-congʳ (χ-⊕ x u v) ⟨
  χ x (u ⊕ v) * f x         ≈⟨ *-congʳ (χ-comm x (u ⊕ v)) ⟩
  χ (u ⊕ v) x * f x         ∎
