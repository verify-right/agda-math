{-# OPTIONS --safe --without-K #-}
-- One variable over 𝔽₃, box {1, x}.
--   * F₁ = x, F₂ = x + 2 (= x − 1): the decision returns g = (1, 2), since
--     1·x + 2·(x + 2) = 3x + 4 = 1; hence F₁, F₂ have no common zero
--     (`no-common-zero`, by `refutes`).
--   * F₁ = x alone: no combination equals 1 (x = 0 is a common zero), and
--     the decision returns a dual functional instead (`no-certificate`).
module Certificate.MacaulayExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Product.Base using (∃; _,_)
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

open CommutativeRing 𝔽₃ using (_*_; isCommutativeRing)

inverse : ∀ y → ¬ y ≡ 0F → ∃ λ z → y * z ≡ 1F
inverse 0F ne = ⊥-elim (ne refl)
inverse 1F _ = 1F , refl
inverse 2F _ = 2F , refl

open import Certificate.Macaulay isCommutativeRing
open import Certificate.MacaulayDecide isCommutativeRing inverse
open Box 1 1

columns : col 0F ≡ 0 ∷ [] Data.Product.Base.× col 1F ≡ 1 ∷ []
columns = refl , refl

F : Fin 2 → SPoly 1
F 0F = (1F , 1 ∷ []) ∷ []
F 1F = (1F , 1 ∷ []) ∷ (2F , 0 ∷ []) ∷ []

open Macaulay F (λ i → i) (λ _ → 0 ∷ [])

outcome : ∀ {r} (M : Fin r → Fin N → Fin 3) → Vec (Fin 3) r ⊎ Bool
outcome M with decide-certificate M 0F
... | inj₁ (g , _) = inj₁ (tabulate g)
... | inj₂ _ = inj₂ false

found : outcome macaulay ≡ inj₁ (1F ∷ 2F ∷ [])
found = refl

g : Fin 2 → Fin 3
g 0F = 1F
g 1F = 2F

no-common-zero : ∀ x → ¬ CommonZero x
no-common-zero = refutes (λ ()) supported g 0F refl is-one
  where
  supported : ∀ ρ → Box.Supported 1 1 (shifted ρ)
  supported 0F = (1F , refl) ∷ []
  supported 1F = (1F , refl) ∷ (0F , refl) ∷ []
  is-one : ∀ j → rowComb g j ≡ _
  is-one 0F = refl
  is-one 1F = refl

-- F₁ = x alone has no certificate in this box.
F′ : Fin 1 → SPoly 1
F′ 0F = (1F , 1 ∷ []) ∷ []

no-certificate : outcome (Macaulay.macaulay F′ (λ i → i) (λ _ → 0 ∷ [])) ≡ inj₂ false
no-certificate = refl
