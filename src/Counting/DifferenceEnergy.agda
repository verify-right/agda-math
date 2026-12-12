{-# OPTIONS --safe --without-K #-}
-- Difference counts have the same energy as sum counts.
--
-- For A, B in a finite abelian group let d(z) = #{(a, b) ∈ A × B : a − b = z}
-- (`Counting.DifferenceCount.differences`) and r(z) = #{(a, b) : a + b = z}
-- (`Counting.EnergySumset.representations`). Then
--   Σ_z d(z)² = Σ_z r(z)² = E(A, B)                   (`difference-energy`),
-- both sides counting quadruples with a + b′ = a′ + b. Proof: d is the
-- sum count of A and −B (`differences-reflect`), and the correlation of
-- −B equals that of B (`corr-reflect`), so `EnergyFourier.energy-correlation`
-- gives the same value Σ_h corr_A(h)·corr_B(h) for both energies.
-- Reference: Tao and Vu, *Additive Combinatorics* (2006), Def. 2.8
-- (additive energy).
open import Data.Nat.Base using (ℕ)
open import Fourier.Enumeration using (Group)
module Counting.DifferenceEnergy {n : ℕ} (G : Group n) where

import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (permutation)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Bundles using (AbelianGroup)
import Algebra.Properties.AbelianGroup
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid as NS using ()
open import Algebra.FiniteSums ℤP.+-*-commutativeRing using (sum; sum-cong)
open import Fourier.Reindex ℤP.+-*-commutativeRing using (reindex)
open import Fourier.MixedEnergy ℤP.+-*-commutativeRing using (module On)
open import Counting.FreeOrbits using ([_])
open import Counting.ProductInjection using (Subset)
open import Counting.DifferenceCount G using (differences)
open import Counting.EnergySumset G using (representations; energy)
open import Counting.EnergyFourier G using (energy-correlation)

open Group G using (_∙_; neg; comm; translate)
open On G using (corr; backward)

private
  group : AbelianGroup 0ℓ 0ℓ
  group = record { isAbelianGroup = Group.laws G }
  module AG = Algebra.Properties.AbelianGroup group

  reflect : Subset n → Subset n
  reflect B b = B (neg b)

  -- −(−(z + b) + z) = b.
  undo : ∀ z b → neg (neg (z ∙ b) ∙ z) ≡ b
  undo z b = trans (cong (λ u → neg (u ∙ z)) (sym (AG.⁻¹-∙-comm z b)))
    (trans (cong neg (trans (comm _ z) (sym (Group.assoc G z (neg z) (neg b)))))
      (trans (cong (λ u → neg (u ∙ neg b)) (Group.inverseʳ G z))
        (trans (cong neg (Group.identityˡ G (neg b))) (AG.⁻¹-involutive b))))

  ℕ-translate : ∀ t (h : Fin n → ℕ) → NS.sum (λ b → h (t ∙ b)) ≡ NS.sum h
  ℕ-translate t h = sym (NS.sum-permute h (translate t))

differences-reflect : ∀ A B z → differences A B z ≡ representations A (reflect B) z
differences-reflect A B z = begin
  NS.sum (λ b → [ B b ] ℕ.* [ A (z ∙ b) ])
    ≡⟨ NS.sum-cong-≋ {n} (λ b → trans (ℕP.*-comm [ B b ] _) (cong (λ u → [ A (z ∙ b) ] ℕ.* [ B u ]) (sym (undo z b)))) ⟩
  NS.sum (λ b → [ A (z ∙ b) ] ℕ.* [ B (neg (neg (z ∙ b) ∙ z)) ])
    ≡⟨ ℕ-translate z (λ a → [ A a ] ℕ.* [ B (neg (neg a ∙ z)) ]) ⟩
  representations A (reflect B) z ∎
  where open ≡-Reasoning

corr-reflect : ∀ (g : Fin n → ℤ) h → corr (λ b → g (neg b)) h ≡ corr g h
corr-reflect g h = begin
  sum n (λ x → g (neg x) ℤ.* g (neg (x ∙ h)))
    ≡⟨ sym (reindex (permutation neg neg AG.⁻¹-involutive AG.⁻¹-involutive) (λ x → g (neg x) ℤ.* g (neg (x ∙ h)))) ⟩
  sum n (λ y → g (neg (neg y)) ℤ.* g (neg (neg y ∙ h)))
    ≡⟨ sum-cong n _ _ (λ y → cong₂ (λ u v → g u ℤ.* g v) (AG.⁻¹-involutive y) (minus y)) ⟩
  sum n (λ y → g y ℤ.* g (y ∙ neg h))
    ≡⟨ backward g h ⟩
  corr g h ∎
  where
  open ≡-Reasoning
  -- −(−y + h) = y − h.
  minus : ∀ y → neg (neg y ∙ h) ≡ y ∙ neg h
  minus y = trans (sym (AG.⁻¹-∙-comm (neg y) h)) (cong (_∙ neg h) (AG.⁻¹-involutive y))

difference-energy : ∀ A B → NS.sum (λ z → differences A B z ℕ.* differences A B z) ≡ energy A B
difference-energy A B = ℤP.+-injective (begin
  + NS.sum (λ z → differences A B z ℕ.* differences A B z)
    ≡⟨ cong +_ (NS.sum-cong-≋ {n} (λ z → cong₂ ℕ._*_ (differences-reflect A B z) (differences-reflect A B z))) ⟩
  + energy A (reflect B)
    ≡⟨ energy-correlation A (reflect B) ⟩
  sum n (λ h → corr (λ a → + [ A a ]) h ℤ.* corr (λ b → + [ B (neg b) ]) h)
    ≡⟨ sum-cong n _ _ (λ h → cong (corr (λ a → + [ A a ]) h ℤ.*_) (corr-reflect (λ b → + [ B b ]) h)) ⟩
  sum n (λ h → corr (λ a → + [ A a ]) h ℤ.* corr (λ b → + [ B b ]) h)
    ≡⟨ sym (energy-correlation A B) ⟩
  + energy A B ∎)
  where open ≡-Reasoning
