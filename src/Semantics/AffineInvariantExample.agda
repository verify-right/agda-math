{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃ the update (x, y) ↦ (x + 1, y − 1) conserves x + y.
-- In homogeneous coordinates (1, x, y), the forms a with T̂ᵀa = a form a
-- space of dimension 2 (`conserved-forms`), spanned by the constant 1 and
-- x + y. The form x + y vanishes at (0, 0), so it is an inductive invariant
-- and proves the safety property x + y = 0 for all reachable states.
module Semantics.AffineInvariantExample where

open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (∃; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₃ : CommutativeRing _ _
𝔽₃ = ring (modular 2) (from-yes (laws? (modular 2)))

open CommutativeRing 𝔽₃ using (_*_)

inverse₃ : ∀ y → ¬ y ≡ 0F → ∃ λ z → y * z ≡ 1F
inverse₃ 0F ne = ⊥-elim (ne refl)
inverse₃ 1F _ = 1F , refl
inverse₃ 2F _ = 2F , refl

open import Semantics.AffineInvariant (CommutativeRing.isCommutativeRing 𝔽₃) inverse₃
open import LinearAlgebra.CommonFixed (CommutativeRing.isCommutativeRing 𝔽₃) Data.Fin.Properties._≟_ inverse₃ using (Fixed; module Basis)
open import Semantics.PolynomialInvariant (CommutativeRing.isCommutativeRing 𝔽₃) inverse₃ using (module System)
open import Certificate.Macaulay (CommutativeRing.isCommutativeRing 𝔽₃) using (SPoly; evalS)

-- x ↦ x + 0·y + 1, y ↦ 0·x + y + 2 (= y − 1).
M : Fin 2 → Fin 2 → Fin 3
M 0F 0F = 1F
M 0F 1F = 0F
M 1F 0F = 0F
M 1F 1F = 1F

c : Fin 2 → Fin 3
c 0F = 1F
c 1F = 2F

-- The form x + y: coefficients (constant, x, y).
form : Fin 3 → Fin 3
form 0F = 0F
form 1F = 1F
form 2F = 1F


fixed : Fixed (λ j i → homog M c i j) form
fixed 0F = refl
fixed 1F = refl
fixed 2F = refl

conserved-forms : Basis.nullity (λ (_ : Fin 1) j i → homog M c i j) ≡ 2
conserved-forms = refl

module A = Affine {s = 1} M c (λ _ → form) (λ _ → fixed)

x₀ : Vec (Fin 3) 2
x₀ = 0F ∷ 0F ∷ []

verified : System.Verified A.T x₀ A.I (A.I 0F)
verified = record
  { init = λ { 0F → refl }
  ; preserve = λ x inv r → Eq.trans (A.preserve x 0F) (inv 0F)
  ; safe = λ x inv → inv 0F }
  where import Relation.Binary.PropositionalEquality as Eq
