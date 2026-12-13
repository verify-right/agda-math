{-# OPTIONS --safe --without-K #-}
-- The swap relation over 𝔽₂: (x₀, x₁) → (y₀, y₁) with y₀ = x₁ and y₁ = x₀,
-- given as the polynomial equations y₀ − x₁ = 0 and y₁ − x₀ = 0 in four
-- variables (x₀, x₁, y₀, y₁). From (0, 1) the invariant x₀ + x₁ − 1 = 0
-- implies safety x₀·x₁ = 0. Preservation is certified in four variables.
module Semantics.RelationalInvariantExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₂ : CommutativeRing _ _
𝔽₂ = ring (modular 1) (from-yes (laws? (modular 1)))

inverse₂ : ∀ y → ¬ y ≡ 0F → ∃ λ z → CommutativeRing._*_ 𝔽₂ y z ≡ 1F
inverse₂ 0F ne = ⊥-elim (ne refl)
inverse₂ 1F _ = 1F , refl

open import Certificate.Macaulay (CommutativeRing.isCommutativeRing 𝔽₂) using (SPoly)
open import Certificate.FiniteNullstellensatz (CommutativeRing.isCommutativeRing 𝔽₂) inverse₂ (λ ()) using (decide)
open import Semantics.RelationalInvariant (CommutativeRing.isCommutativeRing 𝔽₂) inverse₂ (λ ())

-- Variables (x₀, x₁, y₀, y₁).
swap : Fin 2 → SPoly 4
swap 0F = (1F , 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) ∷ (1F , 0 ∷ 1 ∷ 0 ∷ 0 ∷ []) ∷ []
swap 1F = (1F , 0 ∷ 0 ∷ 0 ∷ 1 ∷ []) ∷ (1F , 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) ∷ []

sum-one xy : SPoly 2
sum-one = (1F , 1 ∷ 0 ∷ []) ∷ (1F , 0 ∷ 1 ∷ []) ∷ (1F , 0 ∷ 0 ∷ []) ∷ []
xy = (1F , 1 ∷ 1 ∷ []) ∷ []

open Relational {s = 1} swap (0F ∷ 1F ∷ []) (λ _ → sum-one) xy

right : ∀ {A B : Set} → A ⊎ B → Bool
right (inj₁ _) = false
right (inj₂ _) = true

extract : ∀ {A B : Set} (x : A ⊎ B) → right x ≡ true → B
extract (inj₂ b) _ = b

certificates : Certificates
certificates = record
  { init = λ { 0F → refl }
  ; preserve = λ { 0F → extract (decide Gens (liftR′ sum-one)) refl }
  ; safe = extract (decide (λ _ → sum-one) xy) refl }
  where liftR′ = liftR

-- Every state reachable under the swap relation satisfies x₀·x₁ = 0.
reachable-safe : ∀ {x} → Reach x → Safe x
reachable-safe = reach-safe (verified certificates)
