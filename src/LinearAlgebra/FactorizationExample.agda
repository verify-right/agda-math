{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃ with S = [[1,1,0],[0,1,1]]: the row (1,2,1) is S₀ + S₁, and
-- `alternative` returns the coefficients (1,1); the row (1,0,0) is not a
-- combination, and `alternative` returns v = (1,2,1) with S·v = 0 and
-- (1,0,0)·v = 1 ≠ 0.
module LinearAlgebra.FactorizationExample where

open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Product.Base using (∃; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; tabulate; []; _∷_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₃ : CommutativeRing _ _
𝔽₃ = ring (modular 2) (from-yes (laws? (modular 2)))

open CommutativeRing 𝔽₃ using (_*_)

inverse : ∀ y → ¬ y ≡ 0F → ∃ λ z → y * z ≡ 1F
inverse 0F ne = ⊥-elim (ne refl)
inverse 1F _ = 1F , refl
inverse 2F _ = 2F , refl

open import LinearAlgebra.Factorization (CommutativeRing.isCommutativeRing 𝔽₃) Data.Fin.Properties._≟_ inverse

S : Fin 2 → Fin 3 → Fin 3
S 0F 0F = 1F
S 0F 1F = 1F
S 0F 2F = 0F
S 1F 0F = 0F
S 1F 1F = 1F
S 1F 2F = 1F

g₁ g₂ : Fin 3 → Fin 3
g₁ 0F = 1F
g₁ 1F = 2F
g₁ 2F = 1F
g₂ 0F = 1F
g₂ _ = 0F

-- Coefficients (inj₁) or separating vector (inj₂), as vectors.
witness : ∀ {r d} (S : Fin r → Fin d → Fin 3) g → Vec (Fin 3) r ⊎ Vec (Fin 3) d
witness S g with alternative S g
... | inj₁ (F , _) = inj₁ (tabulate F)
... | inj₂ (v , _) = inj₂ (tabulate v)

combination : witness S g₁ ≡ inj₁ (1F ∷ 1F ∷ [])
combination = refl

separated : witness S g₂ ≡ inj₂ (1F ∷ 2F ∷ 1F ∷ [])
separated = refl
