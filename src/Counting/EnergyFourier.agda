{-# OPTIONS --safe --without-K #-}
-- The counting energy Σ_z r(z)² of `Counting.EnergySumset` equals the mixed
-- energy of `Fourier.MixedEnergy` on indicators (over ℤ):
--   Σ_z r(z)² = Σ_{a, a′, y} 1_A(a) 1_A(a′) 1_B(y) 1_B(a + y − a′)
-- (`energy-mixed`). Proof: expand r(z)² into a double sum, move the sum
-- over z inside, and substitute z = a + y.
-- So `Fourier.MixedEnergy.energy-corr` (energy = Σ_h corr_A(h)·corr_B(h))
-- applies to the counting energy.
-- Reference: Tao and Vu, *Additive Combinatorics* (2006), Def. 2.8.
open import Data.Nat.Base using (ℕ)
open import Fourier.Enumeration using (Group)
module Counting.EnergyFourier {n : ℕ} (G : Group n) where

import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid as NS using ()
open import Algebra.FiniteSums ℤP.+-*-commutativeRing using (sum; sum-cong; sum-mulˡ; sum-mulʳ; sum-swap)
open import Fourier.Reindex ℤP.+-*-commutativeRing using (translate-sum)
open import Fourier.MixedEnergy ℤP.+-*-commutativeRing using (module On)
open import Counting.FreeOrbits using ([_])
open import Counting.ProductInjection using (Subset)
open import Counting.EnergySumset G using (representations; energy)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
import Data.Integer.Tactic.RingSolver as ZR

open Group G using (_∙_; neg; assoc; comm; inverseʳ; identityˡ)
open On G using (corr; energy-corr) renaming (energy to mixed)

private
  -- The embedding ℕ → ℤ commutes with finite sums.
  pos-sum : ∀ {m} (f : Fin m → ℕ) → + NS.sum f ≡ sum m (λ i → + f i)
  pos-sum {ℕ.zero} f = refl
  pos-sum {ℕ.suc m} f = trans (ℤP.pos-+ (f F.zero) _) (cong (λ s → (+ f F.zero) ℤ.+ s) (pos-sum (λ i → f (F.suc i))))

  -- −a + (a + y) = y.
  back : ∀ a y → neg a ∙ (a ∙ y) ≡ y
  back a y = trans (sym (assoc (neg a) a y)) (trans (cong (_∙ y) (trans (comm (neg a) a) (inverseʳ a))) (identityˡ y))

  -- −a′ + (a + y) = (a + y) − a′.
  flip : ∀ a′ z → neg a′ ∙ z ≡ z ∙ neg a′
  flip a′ z = comm (neg a′) z

module _ (A B : Subset n) where
  private
    f g : Fin n → ℤ
    f a = + [ A a ]
    g b = + [ B b ]
    -- ι r(z) = Σ_a f(a)·g(−a + z).
    r : Fin n → ℤ
    r z = sum n (λ a → f a ℤ.* g (neg a ∙ z))
    r-pos : ∀ z → + representations A B z ≡ r z
    r-pos z = trans (pos-sum (λ a → [ A a ] ℕ.* [ B (neg a ∙ z) ]))
      (sum-cong n (λ a → + ([ A a ] ℕ.* [ B (neg a ∙ z) ])) (λ a → f a ℤ.* g (neg a ∙ z)) (λ a → ℤP.pos-* [ A a ] [ B (neg a ∙ z) ]))

    T : Fin n → Fin n → Fin n → ℤ
    T z a a′ = f a ℤ.* g (neg a ∙ z) ℤ.* (f a′ ℤ.* g (neg a′ ∙ z))

  energy-mixed : + energy A B ≡ mixed f g
  energy-mixed = begin
    + energy A B
      ≡⟨ trans (pos-sum (λ z → representations A B z ℕ.* representations A B z))
           (sum-cong n (λ z → + (representations A B z ℕ.* representations A B z)) (λ z → r z ℤ.* r z)
             (λ z → trans (ℤP.pos-* (representations A B z) _) (cong₂ ℤ._*_ (r-pos z) (r-pos z)))) ⟩
    sum n (λ z → r z ℤ.* r z)
      ≡⟨ sum-cong n (λ z → r z ℤ.* r z) (λ z → sum n λ a → sum n λ a′ → T z a a′)
           (λ z → trans (sym (sum-mulʳ n (r z) (λ a → f a ℤ.* g (neg a ∙ z))))
             (sum-cong n (λ a → f a ℤ.* g (neg a ∙ z) ℤ.* r z) (λ a → sum n (T z a))
               (λ a → sym (sum-mulˡ n (f a ℤ.* g (neg a ∙ z)) (λ a′ → f a′ ℤ.* g (neg a′ ∙ z)))))) ⟩
    sum n (λ z → sum n λ a → sum n λ a′ → T z a a′)
      ≡⟨ trans (sum-swap n n (λ z a → sum n (T z a)))
           (sum-cong n (λ a → sum n λ z → sum n (T z a)) (λ a → sum n λ a′ → sum n λ z → T z a a′)
             (λ a → sum-swap n n (λ z a′ → T z a a′))) ⟩
    sum n (λ a → sum n λ a′ → sum n λ z → T z a a′)
      ≡⟨ sum-cong n (λ a → sum n λ a′ → sum n λ z → T z a a′) (λ a → sum n λ a′ → sum n λ y → U a a′ y)
           (λ a → sum-cong n (λ a′ → sum n λ z → T z a a′) (λ a′ → sum n (U a a′))
             (λ a′ → trans (sym (translate-sum G a (λ z → T z a a′)))
               (sum-cong n (λ y → T (a ∙ y) a a′) (U a a′) (λ y → step a a′ y)))) ⟩
    mixed f g ∎
    where
    open ≡-Reasoning
    U : Fin n → Fin n → Fin n → ℤ
    U a a′ y = f a ℤ.* f a′ ℤ.* g y ℤ.* g ((a ∙ y) ∙ neg a′)
    shuffle : ∀ p q s t → p ℤ.* q ℤ.* (s ℤ.* t) ≡ p ℤ.* s ℤ.* q ℤ.* t
    shuffle = ZR.solve-∀
    step : ∀ a a′ y → T (a ∙ y) a a′ ≡ U a a′ y
    step a a′ y = trans (cong₂ (λ u v → f a ℤ.* g u ℤ.* (f a′ ℤ.* g v)) (back a y) (flip a′ (a ∙ y)))
      (shuffle (f a) (g y) (f a′) (g ((a ∙ y) ∙ neg a′)))

  -- E = Σ_h corr_A(h)·corr_B(h).
  energy-correlation : + energy A B ≡ sum n (λ h → corr f h ℤ.* corr g h)
  energy-correlation = trans energy-mixed (energy-corr f g)
