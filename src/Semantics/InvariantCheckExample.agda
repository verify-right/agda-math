{-# OPTIONS --safe --without-K #-}

-- On Fin 6 with s ↦ s + 2 (mod 6) from 0: "s is even" is inductive,
-- while "s < 4" is not (counterexample s = 2, step 4).
module Semantics.InvariantCheckExample where

open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Nat.Base using (ℕ; _<ᵇ_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (T?)

step : Fin 6 → Fin 6
step zero = suc (suc zero)
step (suc zero) = suc (suc (suc zero))
step (suc (suc zero)) = suc (suc (suc (suc zero)))
step (suc (suc (suc zero))) = suc (suc (suc (suc (suc zero))))
step (suc (suc (suc (suc zero)))) = zero
step (suc (suc (suc (suc (suc zero))))) = suc zero

open import Semantics.InvariantCheck step zero

evenᵇ : Fin 6 → Bool
evenᵇ zero = true
evenᵇ (suc zero) = false
evenᵇ (suc (suc s)) = evenᵇ′ s
  where
  evenᵇ′ : Fin 4 → Bool
  evenᵇ′ zero = true
  evenᵇ′ (suc zero) = false
  evenᵇ′ (suc (suc zero)) = true
  evenᵇ′ (suc (suc (suc zero))) = false

left? : ∀ {a b} {A : Set a} {B : Set b} → A ⊎ B → Bool
left? (inj₁ _) = true
left? (inj₂ _) = false

even-inductive : left? (check {I = λ s → T (evenᵇ s)} (λ s → T? (evenᵇ s))) ≡ true
even-inductive = refl

small-not-inductive : left? (check {I = λ s → T (toℕ s <ᵇ 4)} (λ s → T? (toℕ s <ᵇ 4))) ≡ false
small-not-inductive = refl
