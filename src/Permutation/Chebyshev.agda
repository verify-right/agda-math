{-# OPTIONS --safe --without-K #-}
-- The Chebyshev (ℓ∞) distance between permutations.
--
-- For π, σ of {0, …, n−1}, d∞(π, σ) = max_j |π(j) − σ(j)|; codes in this
-- metric correct limited-magnitude errors in rank modulation for flash
-- memory. The definitions work for arbitrary maps Fin n → ℕ. Results:
--   * d∞(f, g) ≤ k iff |f(j) − g(j)| ≤ k for all j (`dist-≤`, `≤-dist`);
--   * d∞ is a metric: `dist-self`, `dist-zero`, `dist-comm`,
--     `dist-triangle`;
--   * right invariance d∞(f ∘ τ, g ∘ τ) = d∞(f, g) for every permutation τ
--     (`dist-right-invariant`); with τ = σ⁻¹ this gives
--     d∞(π, σ) = d∞(π ∘ σ⁻¹, id).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/ChebyshevPermutation.lean,
--   `Equiv.Perm.chebyshevDist`, `chebyshevDist_le_iff`, `chebyshevDist_self`,
--   `chebyshevDist_comm`, `chebyshevDist_triangle`, `chebyshevDist_eq_zero_iff`,
--   `chebyshevDist_mul_right` (generalization from permutations to maps
--   Fin n → ℕ, except right invariance, which needs a permutation τ).
-- Reference: I. Tamo, M. Schwartz, "Correcting limited-magnitude errors in
-- the rank-modulation scheme", IEEE Trans. Inf. Theory 56 (2010),
-- 2551–2560, §II.
module Permutation.Chebyshev where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_; _⟨$⟩ˡ_; inverseʳ)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality

-- max_j f(j).
sup : ∀ {n} → (Fin n → ℕ) → ℕ
sup {zero} f = 0
sup {suc n} f = f zero ⊔ sup (f ∘ suc)

sup-≤ : ∀ {n} (f : Fin n → ℕ) {k} → (∀ j → f j ≤ k) → sup f ≤ k
sup-≤ {zero} f _ = z≤n
sup-≤ {suc n} f le = ⊔-lub (le zero) (sup-≤ (f ∘ suc) (le ∘ suc))

≤-sup : ∀ {n} (f : Fin n → ℕ) j → f j ≤ sup f
≤-sup f zero = m≤m⊔n _ _
≤-sup f (suc j) = ≤-trans (≤-sup (f ∘ suc) j) (m≤n⊔m _ _)

dist : ∀ {n} → (Fin n → ℕ) → (Fin n → ℕ) → ℕ
dist f g = sup (λ j → ∣ f j - g j ∣)

≤-dist : ∀ {n} (f g : Fin n → ℕ) j → ∣ f j - g j ∣ ≤ dist f g
≤-dist f g = ≤-sup (λ j → ∣ f j - g j ∣)

dist-≤ : ∀ {n} (f g : Fin n → ℕ) {k} → (∀ j → ∣ f j - g j ∣ ≤ k) → dist f g ≤ k
dist-≤ f g = sup-≤ (λ j → ∣ f j - g j ∣)

dist-self : ∀ {n} (f : Fin n → ℕ) → dist f f ≡ 0
dist-self f = n≤0⇒n≡0 (dist-≤ f f (λ j → ≤-reflexive (∣n-n∣≡0 (f j))))

dist-zero : ∀ {n} (f g : Fin n → ℕ) → dist f g ≡ 0 → ∀ j → f j ≡ g j
dist-zero f g d≡0 j = ∣m-n∣≡0⇒m≡n (n≤0⇒n≡0 (≤-trans (≤-dist f g j) (≤-reflexive d≡0)))

dist-comm : ∀ {n} (f g : Fin n → ℕ) → dist f g ≡ dist g f
dist-comm f g = ≤-antisym
  (dist-≤ f g (λ j → ≤-trans (≤-reflexive (∣-∣-comm (f j) (g j))) (≤-dist g f j)))
  (dist-≤ g f (λ j → ≤-trans (≤-reflexive (∣-∣-comm (g j) (f j))) (≤-dist f g j)))

dist-triangle : ∀ {n} (f g h : Fin n → ℕ) → dist f h ≤ dist f g + dist g h
dist-triangle f g h = dist-≤ f h (λ j →
  ≤-trans (∣-∣-triangle (f j) (g j) (h j)) (+-mono-≤ (≤-dist f g j) (≤-dist g h j)))

------------------------------------------------------------------------
-- Permutations

-- A permutation as the map j ↦ π(j) ∈ ℕ.
values : ∀ {n} → Permutation′ n → Fin n → ℕ
values π j = toℕ (π ⟨$⟩ʳ j)

dist-right-invariant : ∀ {n} (f g : Fin n → ℕ) (τ : Permutation′ n) →
  dist (f ∘ (τ ⟨$⟩ʳ_)) (g ∘ (τ ⟨$⟩ʳ_)) ≡ dist f g
dist-right-invariant f g τ = ≤-antisym
  (dist-≤ (f ∘ (τ ⟨$⟩ʳ_)) (g ∘ (τ ⟨$⟩ʳ_)) (λ j → ≤-dist f g (τ ⟨$⟩ʳ j)))
  (dist-≤ f g (λ j → subst (λ i → ∣ f i - g i ∣ ≤ _) (inverseʳ τ)
    (≤-dist (f ∘ (τ ⟨$⟩ʳ_)) (g ∘ (τ ⟨$⟩ʳ_)) (τ ⟨$⟩ˡ j))))
