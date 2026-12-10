{-# OPTIONS --safe --without-K #-}
-- Reducing three rows over F₃ to reduced echelon form.
--
-- The rows (1, 1, 0), (2, 2, 0), (0, 1, 1) span a plane. `reduce` returns
-- E = free (1, 2) (pivot (pivot [])), the matrix
--   [ 1 1 0 ]
--   [ 2 0 1 ]
-- whose rows have pivots (last nonzero entries) in columns 1 and 2. The third
-- input row is row₀ + row₁ = (3, 1, 1) = (0, 1, 1).
module LinearAlgebra.ReducedEchelon.ExistenceExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (∃; Σ; _,_; proj₁; proj₂)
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

open import LinearAlgebra.ReducedEchelon.Existence (CommutativeRing.isCommutativeRing 𝔽₃) (λ ()) Data.Fin.Properties._≟_ inverse
open import LinearAlgebra.ReducedEchelon (CommutativeRing.isCommutativeRing 𝔽₃) (λ ()) using (RREF; free; pivot; [])

rs : Fin 3 → Fin 3 → Fin 3
rs 0F 0F = 1F
rs 0F 1F = 1F
rs 0F 2F = 0F
rs 1F 0F = 2F
rs 1F 1F = 2F
rs 1F 2F = 0F
rs 2F 0F = 0F
rs 2F 1F = 1F
rs 2F 2F = 1F

E : RREF 3 2
E = free (1F ∷ 2F ∷ []) (pivot (pivot []))

reduced : form rs ≡ (2 , E)
reduced = refl
