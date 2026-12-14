{-# OPTIONS --safe --without-K #-}
-- The nullity of H is the dimension r of any parametrization of its kernel
-- by matrices E (N × r) and D (r × N) with
--   H·E = 0,   D·E = I_r,   E·D·x = x whenever H·x = 0.
-- With K, S the kernel generators and coordinates of H
-- (`LinearAlgebra.KernelBasis`), L = S·E and R = D·K satisfy
-- R·L = D·(K·S)·E = D·E = I_r and L·R = S·(E·D)·K = S·K = I_ν.
-- Rank monotonicity (rank (M·A) ≤ rank A) and rank ≤ number of rows
-- give r ≤ ν and ν ≤ r. No kernel elements are counted.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.KernelDimension {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-antisym)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; dot; module Solve; Kernel)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; Id; rank-cong; rank≤columns; rank-identity; rank-transpose)
open import LinearAlgebra.KernelBasis isField inverse nontrivial
  using (K; Coord; kernel-generators; coordinates-of-generators; generators-span)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congʳ; ∙-congˡ)
open CommutativeRing Field using (0#)

rank≤rows : ∀ {m n} (M : Matrix m n) → Solve.rank M ≤ m
rank≤rows M = ≤-trans (≤-reflexive (sym (rank-transpose M))) (rank≤columns (M ᵀ))

kernel-nullity : ∀ {M N r} (H : Matrix M N) (E : Matrix N r) (D : Matrix r N) →
  (∀ i k → (H ∙ E) i k ≡ 0#) →
  (∀ i k → (D ∙ E) i k ≡ Id r i k) →
  (∀ x → Kernel H x → ∀ j → dot (E j) (λ i → dot (D i) x) ≡ x j) →
  Solve.nullity H ≡ r
kernel-nullity {r = r} H E D HE DE span = ≤-antisym ν≤r r≤ν
  where
  ν = Solve.nullity H
  L = Coord H ∙ E
  R = D ∙ K H

  -- K·L = E.
  KL : K H ∙ L ≈ E
  KL j k = generators-span H (λ i → E i k) (λ i → HE i k) j

  -- E·R = K.
  ER : E ∙ R ≈ K H
  ER j k = span (λ i → K H i k) (λ i → kernel-generators H i k) j

  RL : R ∙ L ≈ Id r
  RL = ≈-trans (∙-assoc D (K H) L) (≈-trans (∙-congʳ D KL) DE)

  LR : L ∙ R ≈ Id ν
  LR = ≈-trans (∙-assoc (Coord H) E R) (≈-trans (∙-congʳ (Coord H) ER) (coordinates-of-generators H))

  r≤ν : r ≤ ν
  r≤ν = ≤-trans (≤-reflexive (sym (rank-identity r)))
    (≤-trans (≤-reflexive (rank-cong (≈-sym RL))) (≤-trans (rank-product R L) (rank≤rows L)))

  ν≤r : ν ≤ r
  ν≤r = ≤-trans (≤-reflexive (sym (rank-identity ν)))
    (≤-trans (≤-reflexive (rank-cong (≈-sym LR))) (≤-trans (rank-product L R) (rank≤rows R)))
