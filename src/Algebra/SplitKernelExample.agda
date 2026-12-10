{-# OPTIONS --safe --without-K #-}
-- V = 𝔽₂ × 𝔽₂, W = 𝔽₂, L(x, y) = y with section s(w) = (0, w);
-- ker L = {(0,0), (1,0)}. For g(x, y) = 1 + 2x:
-- Σ_v g(P v) = 2 · (g(0,0) + g(1,0)) = 2 · 4 = 8.
module Algebra.SplitKernelExample where

open import Data.Nat.Base using (ℕ; _+_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (×-≡,≡→≡)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (from-yes)
open import Function.Bundles using (_↔_; mk↔ₛ′)
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open import Algebra.Construct.DirectProduct using (abelianGroup)
open import Ring.FiniteTable

𝔽₂ : CommutativeRing _ _
𝔽₂ = ring (modular 1) (from-yes (laws? (modular 1)))

𝕎 : AbelianGroup _ _
𝕎 = CommutativeRing.+-abelianGroup 𝔽₂

𝕍 : AbelianGroup _ _
𝕍 = abelianGroup 𝕎 𝕎

open import Algebra.SplitKernel 𝕍 𝕎 ×-≡,≡→≡ (λ e → e) _≟_

L : Fin 2 × Fin 2 → Fin 2
L (x , y) = y

s : Fin 2 → Fin 2 × Fin 2
s w = zero , w

L-+ : ∀ a b → L (AbelianGroup._∙_ 𝕍 a b) ≡ AbelianGroup._∙_ 𝕎 (L a) (L b)
L-+ a b = refl

s-+ : ∀ a b → s (AbelianGroup._∙_ 𝕎 a b) ≡ AbelianGroup._∙_ 𝕍 (s a) (s b)
s-+ a b = refl

eV : Fin 4 ↔ (Fin 2 × Fin 2)
eV = mk↔ₛ′ to from (λ { (zero , zero) → refl ; (zero , suc zero) → refl ; (suc zero , zero) → refl ; (suc zero , suc zero) → refl })
                    (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl ; (suc (suc (suc zero))) → refl })
  where
  to : Fin 4 → Fin 2 × Fin 2
  to zero = zero , zero
  to (suc zero) = zero , suc zero
  to (suc (suc zero)) = suc zero , zero
  to (suc (suc (suc zero))) = suc zero , suc zero
  from : Fin 2 × Fin 2 → Fin 4
  from (zero , zero) = zero
  from (zero , suc zero) = suc zero
  from (suc zero , zero) = suc (suc zero)
  from (suc zero , suc zero) = suc (suc (suc zero))

eK : Fin 2 ↔ Ker L L-+ s s-+ (λ _ → refl)
eK = mk↔ₛ′ (λ x → (x , zero) , refl) (λ { ((x , zero) , refl) → x }) (λ { ((x , zero) , refl) → refl }) (λ _ → refl)

eW : Fin 2 ↔ Fin 2
eW = mk↔ₛ′ (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)

g : Fin 2 × Fin 2 → ℕ
g (x , _) = 1 + 2 * toℕ x

open Sums L L-+ s s-+ (λ _ → refl) ℕP.+-*-commutativeSemiring

total : _ ≡ 8
total = projection-sum eV eK eW g
