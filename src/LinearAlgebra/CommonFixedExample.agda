{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₃, the permutation matrices of the transposition (0 1) and the
-- cycle (0 1 2) generate all permutations of three coordinates. Their
-- common fixed space is spanned by (1, 1, 1): the stacked system has
-- nullity 1, and (1, 1, 1) is fixed by both generators.
module LinearAlgebra.CommonFixedExample where

open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Product.Base using (∃; _,_)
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

open import LinearAlgebra.CommonFixed (CommutativeRing.isCommutativeRing 𝔽₃) Data.Fin.Properties._≟_ inverse

-- Permutation matrix of σ: row j has 1 in column σ j.
perm : (Fin 3 → Fin 3) → Fin 3 → Fin 3 → Fin 3
perm σ j k with Data.Fin.Properties._≟_ (σ j) k
... | Relation.Nullary.yes _ = 1F
... | Relation.Nullary.no _ = 0F

swap cycle : Fin 3 → Fin 3
swap 0F = 1F
swap 1F = 0F
swap 2F = 2F
cycle 0F = 1F
cycle 1F = 2F
cycle 2F = 0F

generators : Fin 2 → Fin 3 → Fin 3 → Fin 3
generators 0F = perm swap
generators 1F = perm cycle

dimension : Basis.nullity generators ≡ 1
dimension = refl

ones-fixed : ∀ i → Fixed (generators i) (λ _ → 1F)
ones-fixed 0F 0F = refl
ones-fixed 0F 1F = refl
ones-fixed 0F 2F = refl
ones-fixed 1F 0F = refl
ones-fixed 1F 1F = refl
ones-fixed 1F 2F = refl
