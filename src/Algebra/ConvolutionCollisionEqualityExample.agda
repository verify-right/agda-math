{-# OPTIONS --safe --without-K #-}
-- ℤ/3, p = q = uniform: p * q = p, so C(p * q) = C(p), and `equality`
-- yields translation invariance p(z ⊖ 0) = p(z ⊖ 1).
module Algebra.ConvolutionCollisionEqualityExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _<_)
import Data.Rational.Properties as QP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.ConvolutionCollisionExample using (_⊖_; shift)
open import Algebra.ConvolutionCollisionEquality _⊖_ shift

u : Fin 3 → ℚ
u _ = + 1 / 3

third>0 : 0ℚ < + 1 / 3
third>0 = toWitness {a? = 0ℚ QP.<? + 1 / 3} _

invariant : ∀ z → u (z ⊖ 0F) ≡ u (z ⊖ 1F)
invariant = equality u u refl (λ _ → QP.<⇒≤ third>0) refl 0F 1F third>0 third>0

_⊕_ : Fin 3 → Fin 3 → Fin 3
a ⊕ 0F = a
0F ⊕ 1F = 1F
1F ⊕ 1F = 2F
2F ⊕ 1F = 0F
0F ⊕ 2F = 2F
1F ⊕ 2F = 0F
2F ⊕ 2F = 1F

flat : u 0F ≡ u 2F
flat = self-uniform _⊕_ (λ { 0F 0F → refl ; 0F 1F → refl ; 0F 2F → refl ; 1F 0F → refl ; 1F 1F → refl ; 1F 2F → refl ; 2F 0F → refl ; 2F 1F → refl ; 2F 2F → refl })
  (λ { 0F 0F → refl ; 0F 1F → refl ; 0F 2F → refl ; 1F 0F → refl ; 1F 1F → refl ; 1F 2F → refl ; 2F 0F → refl ; 2F 1F → refl ; 2F 2F → refl })
  u refl (λ _ → QP.<⇒≤ third>0) refl 0F 2F third>0 third>0
