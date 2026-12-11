{-# OPTIONS --safe --without-K #-}
-- Mixed additive energy is the squared norm of a convolution.
--
-- For f, g : G → R, (f * g)(z) = Σ_x f(x)·g(−x + z)
-- (`Fourier.GroupConvolution.On.difference`). Then
--   energy f g = Σ_z (f * g)(z)²                         (`energy-convolution`),
-- with `Fourier.MixedEnergy.On.energy` f g = Σ_{x,x′,y} f(x)f(x′)g(y)g(x+y−x′).
-- For indicators of A and B, (f * g)(z) is the representation count r(z)
-- of `Counting.EnergySumset`, so its energy Σ r² is this energy.
-- Proof: expand the square, move the z-sum inside, substitute z = x + y
-- (`Fourier.Reindex.translate-sum`).
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ)
open import Fourier.Enumeration using (Group)
module Fourier.EnergyConvolution (R : CommutativeRing 0ℓ 0ℓ) {n : ℕ} (G : Group n) where

open CommutativeRing R
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-comm)
open import Fourier.Reindex R using (translate-sum)
open import Fourier.GroupConvolution R using (module On)
open import Fourier.MixedEnergy R using () renaming (module On to Energy)
open import Ring.IntegerSolver R using (solve; _:*_; _:=_)
open import Relation.Binary.Reasoning.Setoid setoid
open Group G using (_∙_; neg; assoc; comm; inverseˡ; identityˡ)
open On G using (difference)
open Energy G using (energy)

private
  -- −x + (x ∙ y) = y
  cancel : ∀ x y → neg x ∙ (x ∙ y) ≡ y
  cancel x y = P.trans (P.sym (assoc (neg x) x y)) (P.trans (P.cong (_∙ y) (inverseˡ x)) (identityˡ y))

  -- −x′ + (x ∙ y) = (x ∙ y) ∙ (−x′)
  swap : ∀ x x′ y → neg x′ ∙ (x ∙ y) ≡ (x ∙ y) ∙ neg x′
  swap x x′ y = comm (neg x′) (x ∙ y)

energy-convolution : ∀ f g → energy f g ≈ sum (λ z → difference f g z * difference f g z)
energy-convolution f g = sym (begin
  sum (λ z → difference f g z * difference f g z)
    ≈⟨ sum-cong-≋ {n} (λ z → trans (*-distribʳ-sum {n} (difference f g z) _)
         (sum-cong-≋ {n} (λ x → *-distribˡ-sum {n} (f x * g (neg x ∙ z)) _))) ⟩
  sum (λ z → sum (λ x → sum (λ x′ → (f x * g (neg x ∙ z)) * (f x′ * g (neg x′ ∙ z)))))
    ≈⟨ ∑-comm {n} {n} _ ⟩
  sum (λ x → sum (λ z → sum (λ x′ → (f x * g (neg x ∙ z)) * (f x′ * g (neg x′ ∙ z)))))
    ≈⟨ sum-cong-≋ {n} (λ x → ∑-comm {n} {n} _) ⟩
  sum (λ x → sum (λ x′ → sum (λ z → (f x * g (neg x ∙ z)) * (f x′ * g (neg x′ ∙ z)))))
    ≈⟨ sum-cong-≋ {n} (λ x → sum-cong-≋ {n} (λ x′ → sym (translate-sum G x (λ z → (f x * g (neg x ∙ z)) * (f x′ * g (neg x′ ∙ z)))))) ⟩
  sum (λ x → sum (λ x′ → sum (λ y → (f x * g (neg x ∙ (x ∙ y))) * (f x′ * g (neg x′ ∙ (x ∙ y))))))
    ≈⟨ sum-cong-≋ {n} (λ x → sum-cong-≋ {n} (λ x′ → sum-cong-≋ {n} (λ y →
         trans (reflexive (P.cong₂ (λ u v → (f x * g u) * (f x′ * g v)) (cancel x y) (swap x x′ y)))
           (solve 4 (λ a b c d → (a :* b) :* (c :* d) := ((a :* c) :* b) :* d) refl (f x) (g y) (f x′) (g ((x ∙ y) ∙ neg x′)))))) ⟩
  energy f g ∎)
