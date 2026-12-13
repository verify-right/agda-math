{-# OPTIONS --safe --without-K #-}
-- A boolean gadget over 𝔽₃. Wires a, b, o. Constraints:
--   a² − a = 0, b² − b = 0 (a, b are bits) and the gate equation
--   o = a + b − 2ab (XOR of bits, computed in 𝔽₃).
-- Specification: o² − o = 0 (the output is a bit).
-- `decide` proves the specification a polynomial consequence of the
-- constraints (a certificate) and returns the counterexample (a, b, o) =
-- (1, 1, 2) for the faulty gate o = a + b, whose output 2 is not a bit.
-- `Certificate.FiniteNullstellensatz` finds the certificate by enumerating
-- the 27 states; it may use the field equations Xⱼ³ − Xⱼ besides the
-- constraints.
module Certificate.CircuitExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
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

𝔽₃ : CommutativeRing _ _
𝔽₃ = ring (modular 2) (from-yes (laws? (modular 2)))

inverse₃ : ∀ y → ¬ y ≡ 0F → ∃ λ z → CommutativeRing._*_ 𝔽₃ y z ≡ 1F
inverse₃ 0F ne = ⊥-elim (ne refl)
inverse₃ 1F _ = 1F , refl
inverse₃ 2F _ = 2F , refl

open import Certificate.Macaulay (CommutativeRing.isCommutativeRing 𝔽₃) using (SPoly)
open import Certificate.FiniteNullstellensatz (CommutativeRing.isCommutativeRing 𝔽₃) inverse₃ (λ ()) using (decide)

-- Wires (a, b, o) as exponent positions 0, 1, 2.
bitA bitB gate faulty spec : SPoly 3
bitA = (1F , 2 ∷ 0 ∷ 0 ∷ []) ∷ (2F , 1 ∷ 0 ∷ 0 ∷ []) ∷ []
bitB = (1F , 0 ∷ 2 ∷ 0 ∷ []) ∷ (2F , 0 ∷ 1 ∷ 0 ∷ []) ∷ []
-- o − (a + b − 2ab) = o + 2a + 2b + 2ab in 𝔽₃.
gate = (1F , 0 ∷ 0 ∷ 1 ∷ []) ∷ (2F , 1 ∷ 0 ∷ 0 ∷ []) ∷ (2F , 0 ∷ 1 ∷ 0 ∷ []) ∷ (2F , 1 ∷ 1 ∷ 0 ∷ []) ∷ []
-- o − a − b.
faulty = (1F , 0 ∷ 0 ∷ 1 ∷ []) ∷ (2F , 1 ∷ 0 ∷ 0 ∷ []) ∷ (2F , 0 ∷ 1 ∷ 0 ∷ []) ∷ []
spec = (1F , 0 ∷ 0 ∷ 2 ∷ []) ∷ (2F , 0 ∷ 0 ∷ 1 ∷ []) ∷ []

constraints : SPoly 3 → Fin 3 → SPoly 3
constraints g 0F = bitA
constraints g 1F = bitB
constraints g 2F = g

certified? : ∀ {A B : Set} → A ⊎ B → Bool
certified? (inj₁ _) = false
certified? (inj₂ _) = true

counterexample : ∀ {A : Vec (Fin 3) 3 → Set} {B : Set} → Σ (Vec (Fin 3) 3) A ⊎ B → List (Fin 3)
counterexample (inj₁ (p , _)) = Data.Vec.Base.toList p
counterexample (inj₂ _) = []

correct : certified? (decide {s = 3} (constraints gate) spec) ≡ true
correct = refl

incorrect : counterexample (decide {s = 3} (constraints faulty) spec) ≡ 1F ∷ 1F ∷ 2F ∷ []
incorrect = refl
