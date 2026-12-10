{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃, condition a uniform (x, y) on x + y = 1 and observe x. The
-- solutions are (1, 0) + u·N; each value of x has exactly one conditional
-- preimage, both counted directly (`direct`) and through the parametrization
-- (`parametrized-count`).
module LinearAlgebra.ConditionalAffineExample where

open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Product.Base using (∃; _,_)
open import Data.Empty using (⊥-elim)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Properties using (≡-dec)
open import Relation.Nullary using (¬_; Dec)
open import Relation.Nullary.Decidable using (from-yes; _×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable
open import Counting.Finite using (vectors; count)

𝔽₃ : CommutativeRing _ _
𝔽₃ = ring (modular 2) (from-yes (laws? (modular 2)))

open CommutativeRing 𝔽₃ using (_*_)

inverse : ∀ y → ¬ y ≡ 0F → ∃ λ z → y * z ≡ 1F
inverse 0F ne = ⊥-elim (ne refl)
inverse 1F _ = 1F , refl
inverse 2F _ = 2F , refl

open import LinearAlgebra.ConditionalAffine (CommutativeRing.isCommutativeRing 𝔽₃) inverse (λ ())
open import LinearAlgebra.AffineView (CommutativeRing.isCommutativeRing 𝔽₃) using (view)

A : Fin 1 → Fin 2 → Fin 3
A _ _ = 1F

b : Fin 1 → Fin 3
b _ = 1F

x₀ : Fin 2 → Fin 3
x₀ 0F = 1F
x₀ 1F = 0F

B : Fin 1 → Fin 2 → Fin 3
B _ 0F = 1F
B _ 1F = 0F

c : Fin 1 → Fin 3
c _ = 0F

is2 : ∀ (v : Vec (Fin 3) 1) → Dec (v ≡ 2F ∷ [])
is2 v = ≡-dec Data.Fin.Properties._≟_ v (2F ∷ [])

direct : count (vectors 3 2) (λ x → solves? A b x₀ (λ { 0F → refl }) B c x ×? is2 (view c B x)) ≡ 1
direct = refl

parametrized-count : count (vectors 3 2) (λ x → solves? A b x₀ (λ { 0F → refl }) B c x ×? is2 (view c B x)) ≡ 1
parametrized-count = conditional A b x₀ (λ { 0F → refl }) B c is2

-- B·N is the nonzero 1×1 matrix, so each reachable value has 3⁰ = 1 preimage.
open import LinearAlgebra.ConditionalFibre (CommutativeRing.isCommutativeRing 𝔽₃) inverse (λ ())
  using (fibre; target; _≟y_)

one-preimage : count (vectors 3 2) (λ x → solves? A b x₀ (λ { 0F → refl }) B c x ×? (view c B x ≟y target A b x₀ (λ { 0F → refl }) B c (λ _ → 1F))) ≡ 1
one-preimage = fibre A b x₀ (λ { 0F → refl }) B c (λ _ → 1F)
