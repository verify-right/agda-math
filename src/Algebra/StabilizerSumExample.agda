{-# OPTIONS --safe --without-K #-}
-- G = ℤ/2 acting on two points by swapping them; x = 0 has trivial
-- stabilizer. u₀ = (1, 2), u₁ = (2, 1) have ⟨u_a, u_b⟩ = K(a + b) with
-- K(0) = 5, K(1) = 4, so ‖e₀ ⊗ u₀ + e₁ ⊗ u₁‖² = 2·K(0) = 10.
module Algebra.StabilizerSumExample where

import Data.Nat.Properties as ℕP
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

_∙_ : Fin 2 → Fin 2 → Fin 2
zero ∙ b = b
suc zero ∙ zero = suc zero
suc zero ∙ suc zero = zero

inv : Fin 2 → Fin 2
inv a = a

cancelˡ : ∀ a s → inv a ∙ (a ∙ s) ≡ s
cancelˡ zero s = refl
cancelˡ (suc zero) zero = refl
cancelˡ (suc zero) (suc zero) = refl

cancelʳ : ∀ a b → a ∙ (inv a ∙ b) ≡ b
cancelʳ = cancelˡ

act-∙ : ∀ a s y → (a ∙ s) ∙ y ≡ a ∙ (s ∙ y)
act-∙ zero s y = refl
act-∙ (suc zero) zero y = refl
act-∙ (suc zero) (suc zero) zero = refl
act-∙ (suc zero) (suc zero) (suc zero) = refl

open import Algebra.StabilizerSum ℕP.+-*-commutativeSemiring _∙_ inv cancelˡ cancelʳ _∙_ act-∙ cancelˡ
open import Algebra.GramProduct ℕP.+-*-commutativeSemiring using (dot)

u : Fin 2 → Fin 2 → ℕ
u zero zero = 1
u zero (suc _) = 2
u (suc _) zero = 2
u (suc _) (suc _) = 1

K : Fin 2 → ℕ
K zero = 5
K (suc _) = 4

gram : ∀ a b → dot (u a) (u b) ≡ K (inv a ∙ b)
gram zero zero = refl
gram zero (suc zero) = refl
gram (suc zero) zero = refl
gram (suc zero) (suc zero) = refl

norm : dot (W u K gram zero) (W u K gram zero) ≡ 10
norm = stabilizer-sum u K gram zero
