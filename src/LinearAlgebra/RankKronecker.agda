{-# OPTIONS --safe --without-K #-}
-- rank(A ⊗ B) = rank A · rank B over a finite field.
--
-- Tensor the rank factorizations of `RankTranspose.Split`: with
-- A = C·E, D·A·P = I_k and B = C′·E′, D′·B·P′ = I_k′, the mixed product
-- (`Matrix.Kronecker.mixed-product`) gives
--   A ⊗ B = (C ⊗ C′)·(E ⊗ E′)      ⇒ rank(A ⊗ B) ≤ k·k′ (columns of C ⊗ C′),
--   (D ⊗ D′)·(A ⊗ B)·(P ⊗ P′) = I_k ⊗ I_k′ = I_kk′
--                                  ⇒ k·k′ ≤ rank(A ⊗ B),
-- and k = rank A, k′ = rank B (`RankTranspose.Split.rank-pivots`).
-- No tensor product of vector spaces is constructed.
-- Constructive finite-field counterpart of OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/Shared/KroneckerRank.lean,
--   `rank_kronecker`; Mathlib `Matrix.rank_kronecker` is the field version.
-- Reference: R. A. Horn and C. R. Johnson, Topics in Matrix Analysis,
--   Cambridge University Press, 1991, Theorem 4.2.15.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankKronecker {q : ℕ}
  {_⊕_ _⊗′_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗′_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗′ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _*_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-antisym)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve; Field)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; module Split; rank-cong; rank≤columns; rank-identity)
open import Algebra.Bundles using (CommutativeRing)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) as K
open K using (_⊗_; mixed-product; ⊗-cong; ≋-trans; ≋-sym; ·-cong; ≋-refl)

private
  Id≋I : ∀ k → K._≋_ (Id k) (K.I {k})
  Id≋I (suc k) Fin.zero Fin.zero = refl
  Id≋I (suc k) Fin.zero (Fin.suc j) = refl
  Id≋I (suc k) (Fin.suc i) Fin.zero = refl
  Id≋I (suc k) (Fin.suc i) (Fin.suc j) = Id≋I k i j

module _ {m n m′ n′} (A : Matrix m n) (B : Matrix m′ n′) where
  private
    module SA = Split A
    module SB = Split B

  rank-kronecker≤ : Solve.rank (A ⊗ B) ≤ Solve.rank A * Solve.rank B
  rank-kronecker≤ = ≤-trans (≤-reflexive (rank-cong factor))
    (≤-trans (Product.rank-productʳ (SA.C ⊗ SB.C) (SA.E ⊗ SB.E))
      (≤-trans (rank≤columns (SA.C ⊗ SB.C)) (≤-reflexive (sym (Relation.Binary.PropositionalEquality.cong₂ _*_ SA.rank-pivots SB.rank-pivots)))))
    where
    import Relation.Binary.PropositionalEquality
    factor : K._≋_ (A ⊗ B) ((SA.C ⊗ SB.C) ∙ (SA.E ⊗ SB.E))
    factor = ≋-trans (⊗-cong SA.A≡CE SB.A≡CE) (≋-sym (mixed-product SA.C SB.C SA.E SB.E))

  rank-kronecker≥ : Solve.rank A * Solve.rank B ≤ Solve.rank (A ⊗ B)
  rank-kronecker≥ = ≤-trans (≤-reflexive (trans (Relation.Binary.PropositionalEquality.cong₂ _*_ SA.rank-pivots SB.rank-pivots)
                                              (sym (rank-identity (SA.k * SB.k)))))
    (≤-trans (≤-reflexive (rank-cong chain))
      (≤-trans (Product.rank-productʳ ((SA.D ⊗ SB.D) ∙ (A ⊗ B)) (SA.P ⊗ SB.P)) (rank-product (SA.D ⊗ SB.D) (A ⊗ B))))
    where
    import Relation.Binary.PropositionalEquality
    chain : K._≋_ (Id (SA.k * SB.k)) (((SA.D ⊗ SB.D) ∙ (A ⊗ B)) ∙ (SA.P ⊗ SB.P))
    chain = ≋-trans (Id≋I (SA.k * SB.k)) (≋-trans (≋-sym (K.identity {SA.k} {SB.k}))
      (≋-trans (⊗-cong (≋-trans (≋-sym (Id≋I SA.k)) SA.I≡DAP) (≋-trans (≋-sym (Id≋I SB.k)) SB.I≡DAP))
        (≋-trans (≋-sym (mixed-product (SA.D ∙ A) (SB.D ∙ B) SA.P SB.P))
          (·-cong (≋-sym (mixed-product SA.D SB.D A B)) ≋-refl))))

  rank-kronecker : Solve.rank (A ⊗ B) ≡ Solve.rank A * Solve.rank B
  rank-kronecker = ≤-antisym rank-kronecker≤ rank-kronecker≥
