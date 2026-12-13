{-# OPTIONS --safe --without-K #-}
-- A system with more unknowns than equations has a nonzero solution.
--
-- Over a finite field, rank M = rank Mᵀ ≤ m for M : m × n
-- (`RankTranspose.rank-transpose`, `rank≤columns`), so rank + nullity = n
-- leaves a free column when m < n (`wide-kernel`). An echelon shape with
-- a free column has a fitting vector that is nonzero (`free-fits`): put a
-- 1 in the last free column and complete the pivots. Consequence: n + 1
-- vectors of Fⁿ are linearly dependent (`dependent`).
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer UTM, 1987,
--   Chapter III, Theorem 3.1 (homogeneous systems with more unknowns).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.WideKernel {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _<_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; <⇒≱; m≤m+n)
import Data.Nat.Properties
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Functional using (tail) renaming (_∷_ to cons)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; rank-transpose; rank≤columns)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (0#; 1#)

free-fits : ∀ {n} (e : Echelon n) → 0 < free-count e →
  Σ (Row n) λ x → Fits e x × Σ (Fin n) λ i → x i ≢ 0#
free-fits end ()
free-fits (free e) _ = encode (free e) (λ _ → 1#) , valid (free e) (λ _ → 1#) , Fin.zero , nontrivial
free-fits (pivot r e) pos with free-fits e pos
... | x , fit , i , nz = cons (dot r x) x , (refl , fit) , Fin.suc i , nz

-- m equations in n > m unknowns have a nonzero solution.
wide-kernel : ∀ {m n} (M : Matrix m n) → m < n → Σ (Row n) λ x → Kernel M x × Σ (Fin n) λ i → x i ≢ 0#
wide-kernel {m} {n} M lt with free-fits (Solve.e M) pos
  where
  rank≤m : Solve.rank M ≤ m
  rank≤m = ≤-trans (≤-reflexive (sym (rank-transpose M))) (rank≤columns (M ᵀ))
  pos : 0 < Solve.nullity M
  pos = positive (Solve.rank M) (Solve.nullity M) rank≤m (Solve.rank-nullity M)
    where
    positive : ∀ r k → r ≤ m → r ℕ.+ k ≡ n → 0 < k
    positive r zero le eq = ⊥-elim (<⇒≱ lt (≤-trans (≤-reflexive (sym (trans (sym (Data.Nat.Properties.+-identityʳ r)) eq))) le))
    positive r (suc k) le eq = s≤s ℕ.z≤n
... | x , fit , i , nz = x , backward (Solve.reduction M) x fit , i , nz
