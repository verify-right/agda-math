{-# OPTIONS --safe --without-K #-}
-- A hand-written certificate that A = [[1,1,0],[0,1,1],[1,0,1]] has rank 2
-- over 𝔽₂: A = C·E with E = the first two rows of A and
-- C = [[1,0],[0,1],[1,1]], and det A[{0,1},{1,2}] = det [[1,0],[1,1]] = 1.
-- `check` turns it into rank A ≡ 2 without trusting the elimination.
module LinearAlgebra.RankCertificateExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (∃; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable
import Data.Fin.Properties

𝔽₂ : CommutativeRing _ _
𝔽₂ = ring (modular 1) (from-yes (laws? (modular 1)))

inverse₂ : ∀ y → ¬ y ≡ 0F → ∃ λ z → CommutativeRing._*_ 𝔽₂ y z ≡ 1F
inverse₂ 0F ne = ⊥-elim (ne refl)
inverse₂ 1F _ = 1F , refl

open import LinearAlgebra.RankCertificate (CommutativeRing.isCommutativeRing 𝔽₂) inverse₂ (λ ())
import LinearAlgebra.Elimination (CommutativeRing.isCommutativeRing 𝔽₂) Data.Fin.Properties._≟_ inverse₂ as E

A : Fin 3 → Fin 3 → Fin 2
A 0F 2F = 0F
A 1F 0F = 0F
A 2F 1F = 0F
A _ _ = 1F

cert : Certificate A 2
cert = record
  { C = λ { 0F 1F → 0F ; 1F 0F → 0F ; _ _ → 1F }
  ; E = λ i j → A (Data.Fin.Base.inject₁ i) j
  ; factors = λ { 0F 0F → refl ; 0F 1F → refl ; 0F 2F → refl
                ; 1F 0F → refl ; 1F 1F → refl ; 1F 2F → refl
                ; 2F 0F → refl ; 2F 1F → refl ; 2F 2F → refl }
  ; rows = 0F ∷ 1F ∷ []
  ; columns = 1F ∷ 2F ∷ []
  ; nonzero = λ () }
  where import Data.Fin.Base

rank-two : E.Solve.rank A ≡ 2
rank-two = check cert
