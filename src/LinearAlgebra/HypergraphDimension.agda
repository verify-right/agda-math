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

------------------------------------------------------------------------
-- Arithmetic of the dimension formula

open import Relation.Binary.PropositionalEquality using (cong)
open import Data.Nat.Properties using (+-cancelʳ-≡)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

-- With a = rank A, b = rank B, n = a + ν(A), m = a + ν(Aᵀ), q = b + ν(B),
-- p = b + ν(Bᵀ), the number of qubits n·q + m·p splits as
-- (n − a)(q − b) + (m − a)(p − b) + rank ∂₁ + rank ∂₂. Subtraction is avoided.
dimension-balance : ∀ (a b νA νAᵀ νB νT r₁ r₂ : ℕ.ℕ) →
  r₂ + νT * νA ≡ (b + νT) * (a + νA) →
  r₁ + νB * νAᵀ ≡ (b + νB) * (a + νAᵀ) →
  (νA * νB + νAᵀ * νT) + r₁ + r₂ ≡ (a + νA) * (b + νB) + (a + νAᵀ) * (b + νT)
dimension-balance a b νA νAᵀ νB νT r₁ r₂ h₂ h₁ =
  +-cancelʳ-≡ (νB * νAᵀ + νT * νA) _ _
    (trans (solve-∀-left a b νA νAᵀ νB νT r₁ r₂)
    (trans (cong₂ (λ x y → (νA * νB + νAᵀ * νT) + (x + y)) h₁ h₂)
           (solve-∀-right a b νA νAᵀ νB νT)))
  where
  solve-∀-left : ∀ (a b νA νAᵀ νB νT r₁ r₂ : ℕ.ℕ) →
    ((νA * νB + νAᵀ * νT) + r₁ + r₂) + (νB * νAᵀ + νT * νA) ≡
    (νA * νB + νAᵀ * νT) + ((r₁ + νB * νAᵀ) + (r₂ + νT * νA))
  solve-∀-left = solve-∀
  solve-∀-right : ∀ (a b νA νAᵀ νB νT : ℕ.ℕ) →
    (νA * νB + νAᵀ * νT) + ((b + νB) * (a + νAᵀ) + (b + νT) * (a + νA)) ≡
    ((a + νA) * (b + νB) + (a + νAᵀ) * (b + νT)) + (νB * νAᵀ + νT * νA)
  solve-∀-right = solve-∀

dimension-formula : ∀ (n m p q a b νA νAᵀ νB νT r₁ r₂ : ℕ.ℕ) →
  a + νA ≡ n → a + νAᵀ ≡ m → b + νB ≡ q → b + νT ≡ p →
  r₂ + νT * νA ≡ p * n → r₁ + νB * νAᵀ ≡ q * m →
  (νA * νB + νAᵀ * νT) + r₁ + r₂ ≡ n * q + m * p
dimension-formula _ _ _ _ a b νA νAᵀ νB νT r₁ r₂ refl refl refl refl h₂ h₁ =
  dimension-balance a b νA νAᵀ νB νT r₁ r₂ h₂ h₁

-- (n − a)(q − b) + (m − a)(p − b) + rank ∂₁ + rank ∂₂ = n·q + m·p,
-- where the factors are the nullities of A, Aᵀ, B, Bᵀ.
module _ {m n p q′} (A : Matrix m n) (B : Matrix p q′) where
  open import Relation.Binary.PropositionalEquality using (subst)

  hypergraph-dimension :
    (Solve.nullity A * Solve.nullity ((B ᵀ) ᵀ) + Solve.nullity (A ᵀ) * Solve.nullity (B ᵀ))
      + Solve.rank (∂₁ A B) + Solve.rank (∂₂ A B) ≡ n * q′ + m * p
  hypergraph-dimension = dimension-formula n m p q′ (Solve.rank A) (Solve.rank B)
    (Solve.nullity A) (Solve.nullity (A ᵀ)) (Solve.nullity ((B ᵀ) ᵀ)) (Solve.nullity (B ᵀ))
    (Solve.rank (∂₁ A B)) (Solve.rank (∂₂ A B))
    (Solve.rank-nullity A)
    (subst (λ r → r + Solve.nullity (A ᵀ) ≡ m) (rank-transpose A) (Solve.rank-nullity (A ᵀ)))
    (Solve.rank-nullity B)
    (subst (λ r → r + Solve.nullity (B ᵀ) ≡ p) (rank-transpose B) (Solve.rank-nullity (B ᵀ)))
    (rank-∂₂ A B) (rank-∂₁ A B)

-- The same with truncated subtraction: the number of qubits p·m + q·n
-- minus the two boundary ranks.
open import Data.Nat.Base using (_∸_)
open import Data.Nat.Properties using (m+n∸n≡m; *-comm)
open import Relation.Binary.PropositionalEquality using (cong)

private
  shuffle : ∀ (p m q n : ℕ.ℕ) → p * m + q * n ≡ n * q + m * p
  shuffle = solve-∀
  reassoc : ∀ (K r₁ r₂ : ℕ.ℕ) → K + r₁ + r₂ ≡ K + (r₂ + r₁)
  reassoc = solve-∀

dimension-∸ : ∀ (n m p q a b νA νAᵀ νB νT r₁ r₂ : ℕ.ℕ) →
  (νA * νB + νAᵀ * νT) + r₁ + r₂ ≡ n * q + m * p →
  νA ≡ n ∸ a → νAᵀ ≡ m ∸ a → νB ≡ q ∸ b → νT ≡ p ∸ b →
  (p * m + q * n) ∸ (r₂ + r₁) ≡ (n ∸ a) * (q ∸ b) + (m ∸ a) * (p ∸ b)
dimension-∸ n m p q a b νA νAᵀ νB νT r₁ r₂ H eA eAᵀ eB eT =
  trans (cong (_∸ (r₂ + r₁)) eqN)
    (trans (m+n∸n≡m (νA * νB + νAᵀ * νT) (r₂ + r₁))
           (cong₂ _+_ (cong₂ _*_ eA eB) (cong₂ _*_ eAᵀ eT)))
  where
  eqN : p * m + q * n ≡ (νA * νB + νAᵀ * νT) + (r₂ + r₁)
  eqN = trans (shuffle p m q n) (trans (sym H) (reassoc (νA * νB + νAᵀ * νT) r₁ r₂))
