{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃, x + y = 1, 2x + 2y = 0 has no solution. `certify` returns
-- y = (1, 1): y·A = (1 + 2, 1 + 2) = 0 while y·b = 1.
module LinearAlgebra.InconsistencyExample where

open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Product.Base using (∃; _,_)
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

open import LinearAlgebra.Inconsistency (CommutativeRing.isCommutativeRing 𝔽₃) Data.Fin.Properties._≟_ inverse

M : Fin 2 → Fin 2 → Fin 3
M 0F _ = 1F
M 1F _ = 2F

b : Fin 2 → Fin 3
b 0F = 1F
b 1F = 0F

outcome : Vec (Fin 3) 2 ⊎ Vec (Fin 3) 2
outcome with certify M b
... | inj₁ (x , _) = inj₁ (tabulate x)
... | inj₂ (y , _) = inj₂ (tabulate y)

certificate : outcome ≡ inj₂ (1F ∷ 1F ∷ [])
certificate = refl
