{-# OPTIONS --safe --without-K #-}
-- Ranks of the boundary maps of a hypergraph product over any finite field.
--
-- For A : m × n and B : p × q, with C : n × p vectorized by columns,
--   ∂₂ = [I_p ⊗ A ; Bᵀ ⊗ I_n]          (p·m + q·n rows, p·n columns),
--   ∂₁ = [Bᵀ ⊗ I_m | I_q ⊗ A]          (q·m rows, p·m + q·n columns)
-- act as C ↦ (A·C, C·B) and (u, v) ↦ Aᵀ-adjoint pairings. ∂₁ᵀ is the stacked
-- map of Aᵀ and Bᵀ with its blocks exchanged. By
-- `TensorKernelNullity.nullity-stacked`, rank-nullity and
-- rank Mᵀ = rank M:
--   rank ∂₂ + ν(Bᵀ)·ν(A) = p·n,      rank ∂₁ + ν(B)·ν(Aᵀ) = q·m.
-- Over 𝔽₂ the same ∂₁, ∂₂ are the boundary maps of the hypergraph
-- product, and ∂₁·∂₂ = 0 uses 2 = 0 (see agda-qec).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.HypergraphDimension {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_+_; _*_)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; rank-transpose)
open import LinearAlgebra.TensorKernelNullity isField inverse nontrivial
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) as KR

module _ {m n p q′} (A : Matrix m n) (B : Matrix p q′) where
  private
    νA = Solve.nullity A
    νT = Solve.nullity (B ᵀ)
    νAᵀ = Solve.nullity (A ᵀ)
    νB = Solve.nullity ((B ᵀ) ᵀ)

  ∂₂ : Matrix (p * m + q′ * n) (p * n)
  ∂₂ = stacked A B

  ∂₁ᵀ : Matrix (p * m + q′ * n) (q′ * m)
  ∂₁ᵀ = stack ((B ᵀ ᵀ) KR.⊗ KR.I {m}) (KR.I {q′} KR.⊗ (A ᵀ))

  ∂₁ : Matrix (q′ * m) (p * m + q′ * n)
  ∂₁ = ∂₁ᵀ ᵀ

  rank-∂₂ : Solve.rank ∂₂ + νT * νA ≡ p * n
  rank-∂₂ = trans (cong₂ _+_ refl (sym (nullity-stacked A B))) (Solve.rank-nullity ∂₂)

  nullity-∂₁ᵀ : Solve.nullity ∂₁ᵀ ≡ νB * νAᵀ
  nullity-∂₁ᵀ = trans (sym (nullity-swap (KR.I {q′} KR.⊗ (A ᵀ)) ((B ᵀ ᵀ) KR.⊗ KR.I {m})))
    (nullity-stacked (A ᵀ) (B ᵀ))

  rank-∂₁ : Solve.rank ∂₁ + νB * νAᵀ ≡ q′ * m
  rank-∂₁ = trans (cong₂ _+_ (rank-transpose ∂₁ᵀ) (sym nullity-∂₁ᵀ)) (Solve.rank-nullity ∂₁ᵀ)
