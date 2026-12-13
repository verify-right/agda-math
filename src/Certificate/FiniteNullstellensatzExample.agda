{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₂: x − 1 vanishes at the only common zero (1, 1) of x·y − 1, so
-- `decide` returns coefficients A and a witness W with
--   x − 1 ≈ A·(x·y − 1) + Σ b·x^α·(Xⱼ² − Xⱼ)
-- as polynomials; x vanishes nowhere on that zero set and is refuted by
-- the counterexample (1, 1).
module Certificate.FiniteNullstellensatzExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Base
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (∃; Σ; _,_)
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
open import Certificate.FiniteNullstellensatz (CommutativeRing.isCommutativeRing 𝔽₂) inverse₂ (λ ())
  (λ { 0F → refl ; 1F → refl })

xy-1 x x-1 : SPoly 2
xy-1 = (1F , 1 ∷ 1 ∷ []) ∷ (1F , 0 ∷ 0 ∷ []) ∷ []
x = (1F , 1 ∷ 0 ∷ []) ∷ []
x-1 = (1F , 1 ∷ 0 ∷ []) ∷ (1F , 0 ∷ 0 ∷ []) ∷ []

certified? : ∀ {A B : Set} → A ⊎ B → Bool
certified? (inj₁ _) = false
certified? (inj₂ _) = true

consequence : certified? (decide {s = 1} (λ _ → xy-1) x-1) ≡ true
consequence = refl

refuted : ∀ {A : Vec (Fin 2) 2 → Set} {B : Set} → Σ (Vec (Fin 2) 2) A ⊎ B → List (Fin 2)
refuted (inj₁ (p , _)) = Data.Vec.Base.toList p
refuted (inj₂ _) = []

not-consequence : refuted (decide {s = 1} (λ _ → xy-1) x) ≡ 1F ∷ 1F ∷ []
not-consequence = refl
