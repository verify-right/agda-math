{-# OPTIONS --safe --without-K #-}
-- The swap program (x, y) := (y, x) over 𝔽₂ from (0, 1), with invariant
-- x + y − 1 = 0 and safety x·y = 0, verified through algebraic
-- certificates: (x + y − 1)∘T and x·y are combinations of x + y − 1 and the
-- field equations Xⱼ² − Xⱼ. `verified` turns them into the inductive
-- invariant, so every reachable state satisfies x·y = 0.
module Semantics.InvariantCertificateExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ)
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
open import Semantics.InvariantCertificate (CommutativeRing.isCommutativeRing 𝔽₂) inverse₂ (λ ()) (λ { 0F → refl ; 1F → refl })

swap : Fin 2 → SPoly 2
swap 0F = (1F , 0 ∷ 1 ∷ []) ∷ []
swap 1F = (1F , 1 ∷ 0 ∷ []) ∷ []

sum-one xy : SPoly 2
sum-one = (1F , 1 ∷ 0 ∷ []) ∷ (1F , 0 ∷ 1 ∷ []) ∷ (1F , 0 ∷ 0 ∷ []) ∷ []
xy = (1F , 1 ∷ 1 ∷ []) ∷ []

open Certified {s = 1} swap (0F ∷ 1F ∷ []) (λ _ → sum-one) xy

right : ∀ {A B : Set} → A ⊎ B → Bool
right (inj₁ _) = false
right (inj₂ _) = true

extract : ∀ {A B : Set} (x : A ⊎ B) → right x ≡ true → B
extract (inj₂ b) _ = b

certificates : Certificates
certificates = record
  { init = λ _ → refl
  ; preserve = λ { 0F → extract (certify-preserve 0F) refl }
  ; safe = extract certify-safe refl }

-- Every reachable state is safe.
safe : ∀ (n : ℕ) → _
safe n = Semantics.PolynomialInvariant.System.reachable-safe (CommutativeRing.isCommutativeRing 𝔽₂) inverse₂ swap (0F ∷ 1F ∷ []) (λ _ → sum-one) xy (verified certificates) n
  where import Semantics.PolynomialInvariant
