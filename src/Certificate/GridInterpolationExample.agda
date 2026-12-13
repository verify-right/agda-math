{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₂ in two variables: the indicator polynomial of (1, 1), and the
-- counterexample (1, 1) showing that G = x is not a consequence of
-- x·y − 1 = 0 (the only common zero is (1, 1), where x = 1), found by
-- `decide-consequence`; for G = x − 1 it returns a certificate.
module Certificate.GridInterpolationExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (∃; Σ; _,_; proj₁)
import Data.Vec.Base
open import Data.Sum.Base using (inj₁; inj₂)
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

open import Certificate.Macaulay (CommutativeRing.isCommutativeRing 𝔽₂) using (SPoly; evalS)
open import Certificate.GridInterpolation (CommutativeRing.isCommutativeRing 𝔽₂) inverse₂
open Grid 2

-- In 𝔽₂, −1 = 1.
xy-1 x x-1 : SPoly 2
xy-1 = (1F , 1 ∷ 1 ∷ []) ∷ (1F , 0 ∷ 0 ∷ []) ∷ []
x = (1F , 1 ∷ 0 ∷ []) ∷ []
x-1 = (1F , 1 ∷ 0 ∷ []) ∷ (1F , 0 ∷ 0 ∷ []) ∷ []

module Bad = Consequence {s = 1} (λ _ → xy-1) x
module Good = Consequence {s = 1} (λ _ → xy-1) x-1

-- The indicator of (1, 1) at the four points.
indicator : List (Fin 2)
indicator = evalS (δ (1F ∷ 1F ∷ [])) (0F ∷ 0F ∷ []) ∷ evalS (δ (1F ∷ 1F ∷ [])) (0F ∷ 1F ∷ [])
          ∷ evalS (δ (1F ∷ 1F ∷ [])) (1F ∷ 0F ∷ []) ∷ evalS (δ (1F ∷ 1F ∷ [])) (1F ∷ 1F ∷ []) ∷ []

indicator≡ : indicator ≡ 0F ∷ 0F ∷ 0F ∷ 1F ∷ []
indicator≡ = refl

-- (1, 1) is a counterexample for G = x.
counterexample : Bad.Counterexample (1F ∷ 1F ∷ [])
counterexample = (λ _ → refl) , λ ()

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false)
right? : ∀ {A B : Set} → A ⊎ B → Bool
right? (inj₁ _) = false
right? (inj₂ _) = true
certified : right? Good.decide-consequence ≡ true
certified = refl

found : ∀ {A : Vec (Fin 2) 2 → Set} {B : Set} → Σ (Vec (Fin 2) 2) A ⊎ B → List (Fin 2)
found (inj₁ (p , _)) = Data.Vec.Base.toList p
found (inj₂ _) = []

refuted : found Bad.decide-consequence ≡ 1F ∷ 1F ∷ []
refuted = refl
