{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₂, A = [[1,1,0],[0,1,1],[1,0,1]] has rank 2. `nonzero-minor`
-- computes rows {0, 1} and columns {1, 2}: A[{0,1},{1,2}] = [[1,0],[1,1]]
-- has determinant 1. The 3 × 3 minor det A vanishes (`minor-vanishes`).
module LinearAlgebra.RankMinorsExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Nat.Base using (s≤s; z≤n)
import Data.Vec.Base
open import Data.Vec.Base using (Vec; _∷_; toList)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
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

open import LinearAlgebra.RankMinors (CommutativeRing.isCommutativeRing 𝔽₂) inverse₂ (λ ())

A : Fin 3 → Fin 3 → Fin 2
A 0F 2F = 0F
A 1F 0F = 0F
A 2F 1F = 0F
A _ _ = 1F

open Minors A hiding (rows)

open import Data.List.Base using (List)

rows : List (Fin 3)
rows = toList (proj₁ nonzero-minor)

columns′ : List (Fin 3)
columns′ = toList (proj₁ (proj₂ nonzero-minor))

rows≡ : rows ≡ 0F ∷ 1F ∷ []
rows≡ = refl

columns≡ : columns′ ≡ 1F ∷ 2F ∷ []
columns≡ = refl

all : Vec (Fin 3) 3
all = 0F ∷ 1F ∷ 2F ∷ Data.Vec.Base.[]

det-A : minor A all all ≡ 0F
det-A = minor-vanishes all all (s≤s (s≤s (s≤s z≤n)))
