{-# OPTIONS --safe --without-K #-}
-- The inclusion 𝔽₂ → 𝔽₄ = {0, 1, ω, ω + 1} (ω² = ω + 1) preserves rank:
-- A = [[1,1,0],[0,1,1],[1,0,1]] has rank 2 over 𝔽₂ (third row = sum of the
-- first two) and its image has rank 2 over 𝔽₄.
module LinearAlgebra.RankMapExample where

open import Data.Fin.Base using (Fin)
import Data.Fin.Properties
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Product.Base using (∃; _,_; _×_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

𝔽₂ : CommutativeRing _ _
𝔽₂ = ring (modular 1) (from-yes (laws? (modular 1)))

-- Codes: 0, 1, 2 = ω, 3 = ω + 1; addition is XOR of the two bits.
gf4 : Table 4
gf4 = record { _+_ = add ; _*_ = mul ; -_ = λ x → x ; 0# = 0F ; 1# = 1F }
  where
  add mul : Fin 4 → Fin 4 → Fin 4
  add 0F y = y
  add x 0F = x
  add 1F 1F = 0F
  add 1F 2F = 3F
  add 1F 3F = 2F
  add 2F 1F = 3F
  add 2F 2F = 0F
  add 2F 3F = 1F
  add 3F 1F = 2F
  add 3F 2F = 1F
  add 3F 3F = 0F
  mul 0F _ = 0F
  mul _ 0F = 0F
  mul 1F y = y
  mul x 1F = x
  mul 2F 2F = 3F
  mul 2F 3F = 1F
  mul 3F 2F = 1F
  mul 3F 3F = 2F

𝔽₄ : CommutativeRing _ _
𝔽₄ = ring gf4 (from-yes (laws? gf4))

inverse₂ : ∀ y → ¬ y ≡ 0F → ∃ λ z → CommutativeRing._*_ 𝔽₂ y z ≡ 1F
inverse₂ 0F ne = ⊥-elim (ne refl)
inverse₂ 1F _ = 1F , refl

inverse₄ : ∀ y → ¬ y ≡ 0F → ∃ λ z → CommutativeRing._*_ 𝔽₄ y z ≡ 1F
inverse₄ 0F ne = ⊥-elim (ne refl)
inverse₄ 1F _ = 1F , refl
inverse₄ 2F _ = 3F , refl
inverse₄ 3F _ = 2F , refl

ι : Fin 2 → Fin 4
ι 0F = 0F
ι 1F = 1F

open import LinearAlgebra.RankMap (CommutativeRing.isCommutativeRing 𝔽₂) inverse₂ (λ ())
  (CommutativeRing.isCommutativeRing 𝔽₄) inverse₄ (λ ()) ι refl refl
  (λ { 0F 0F → refl ; 0F 1F → refl ; 1F 0F → refl ; 1F 1F → refl })
  (λ { 0F 0F → refl ; 0F 1F → refl ; 1F 0F → refl ; 1F 1F → refl })
import LinearAlgebra.Elimination (CommutativeRing.isCommutativeRing 𝔽₂) Data.Fin.Properties._≟_ inverse₂ as E
import LinearAlgebra.Elimination (CommutativeRing.isCommutativeRing 𝔽₄) Data.Fin.Properties._≟_ inverse₄ as E′

A : Fin 3 → Fin 3 → Fin 2
A 0F 2F = 0F
A 1F 0F = 0F
A 2F 1F = 0F
A _ _ = 1F

computed : E.Solve.rank A ≡ 2 × E′.Solve.rank (map A) ≡ 2
computed = refl , refl

theorem : E′.Solve.rank (map A) ≡ E.Solve.rank A
theorem = rank-map A
