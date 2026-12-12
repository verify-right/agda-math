{-# OPTIONS --safe --without-K #-}
-- Rank factorization and rank of the transpose over a finite field.
--
-- For A (m × n) over a field on Fin q, the reduced row echelon form E
-- (k × n, `ReducedEchelon.Existence.reduce`) gives matrices with
--   A = C·E,   E = D·A,   E·P = I_k                       (`Split`),
-- where C and D hold the coefficients of the two row-space inclusions and
-- P selects the pivot columns (`ReducedEchelon.unit`). Hence
--   k = rank I_k = rank(D·A·P) ≤ rank A ≤ rank C ≤ k,
-- so rank A is the number of pivots k (`rank-pivots`). The steps use
-- rank(M·A) ≤ rank A (`RankMono.rank-product`), rank(A·B) ≤ rank A
-- (`ImageCount.Product.rank-productʳ`), rank I_k = k (`rank-identity`,
-- since every vector is in the image of I_k) and rank ≤ number of columns.
-- Transposing A = C·E gives Aᵀ = Eᵀ·Cᵀ, so rank Aᵀ ≤ rank Eᵀ ≤ k = rank A;
-- applied to Aᵀ this gives rank Aᵀ = rank A (`rank-transpose`: row rank
-- equals column rank). Rank depends only on the entries (`rank-cong`).
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer UTM, 1987,
--   Chapter IV, §3, Theorem 3.1 (row rank = column rank).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankTranspose {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-antisym; m≤m+n; +-cancelʳ-≡)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (lookup)
open import Data.Vec.Functional using (tail)
open import Data.Bool.Base using (if_then_else_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono; rank-product)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Fibres; module Product; space; size-space; power-cancel)
open import LinearAlgebra.ReducedEchelon isField nontrivial using (row; pivot-column; unit)
open import LinearAlgebra.ReducedEchelon.Existence isField nontrivial _≟_ inverse using (reduce)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; 0#; 1#; *-comm; zeroʳ; zeroˡ; *-identityʳ; *-identityˡ; +-identityʳ; +-identityˡ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋) renaming (sum-replicate-zero to zeros)
open import Counting.Finite using (indicator)
import Probability.Finite as PF

infix 10 _ᵀ
_ᵀ : ∀ {m n} → Matrix m n → Matrix n m
(A ᵀ) j i = A i j

Id : ∀ k → Matrix k k
Id k i j = if does (i ≟ j) then 1# else 0#

private
  -- Σ_j δ_lj·x_j = x_l and Σ_j r_j·δ_jl = r_l.
  dot-row : ∀ {n} (l : Fin n) (x : Row n) → dot (Id n l) x ≡ x l
  dot-row {suc n} Fin.zero x = trans (cong₂ _+_ (*-identityˡ _) (trans (sum-cong-≋ {n} (λ j → zeroˡ _)) (zeros n))) (+-identityʳ _)
  dot-row {suc n} (Fin.suc l) x = trans (cong₂ _+_ (zeroˡ _) (dot-row l (tail x))) (+-identityˡ _)

  dot-col : ∀ {n} (r : Row n) (l : Fin n) → dot r (λ j → Id n j l) ≡ r l
  dot-col {suc n} r Fin.zero = trans (cong₂ _+_ (*-identityʳ _) (trans (sum-cong-≋ {n} (λ j → zeroʳ _)) (zeros n))) (+-identityʳ _)
  dot-col {suc n} r (Fin.suc l) = trans (cong₂ _+_ (zeroʳ _) (dot-col (tail r) l)) (+-identityˡ _)

  dot-sym : ∀ {n} (r x : Row n) → dot r x ≡ dot x r
  dot-sym r x = sum-cong-≋ (λ j → *-comm (r j) (x j))

------------------------------------------------------------------------
-- Basic rank facts

rank-cong : ∀ {m n} {M M′ : Matrix m n} → (∀ i j → M i j ≡ M′ i j) → Solve.rank M ≡ Solve.rank M′
rank-cong {M = M} {M′} e = +-cancelʳ-≡ (Solve.nullity M) _ _
  (trans (Solve.rank-nullity M) (trans (sym (Solve.rank-nullity M′)) (cong (Solve.rank M′ ℕ.+_) (sym same))))
  where
  move : ∀ i v → dot (M i) v ≡ dot (M′ i) v
  move i v = sum-cong-≋ (λ j → cong (_* v j) (e i j))
  same : Solve.nullity M ≡ Solve.nullity M′
  same = ≤-antisym (nullity-mono M M′ (λ v k i → trans (sym (move i v)) (k i)))
                   (nullity-mono M′ M (λ v k i → trans (move i v) (k i)))

rank≤columns : ∀ {m n} (M : Matrix m n) → Solve.rank M ≤ n
rank≤columns M = subst (Solve.rank M ≤_) (Solve.rank-nullity M) (m≤m+n _ _)

rank-identity : ∀ k → Solve.rank (Id k) ≡ k
rank-identity k = ≤-antisym (rank≤columns (Id k)) (power-cancel _ _ (≤-reflexive (sym count)))
  where
  open Fibres (Id k) using (reach?; image-count)
  all-reach : ∀ b → indicator (does (reach? b)) ≡ 1
  all-reach b with reach? b
  ... | yes _ = refl
  ... | no none = ⊥-elim (none (lookup b , λ i → dot-row i (lookup b)))
  count : _
  count = trans (sym image-count) (trans (PF.Finite.sum-cong (space k) all-reach)
            (trans (PF.Finite.sum-one (space k)) (size-space k)))

------------------------------------------------------------------------
-- Rank factorization from the reduced row echelon form

module Split {m n} (A : Matrix m n) where
  private
    red = reduce A
  k : ℕ
  k = proj₁ red
  private
    R = proj₁ (proj₂ red)
    spans = proj₁ (proj₂ (proj₂ red))
    inspan = proj₂ (proj₂ (proj₂ red))

  E : Matrix k n
  E i j = row R i j

  C : Matrix m k
  C r = proj₁ (spans r)

  D : Matrix k m
  D i = proj₁ (inspan i)

  P : Matrix n k
  P j l = Id n j (pivot-column R l)

  A≡CE : ∀ r j → A r j ≡ (C ∙ E) r j
  A≡CE r j = proj₂ (spans r) j

  E≡DA : ∀ i j → E i j ≡ (D ∙ A) i j
  E≡DA i j = proj₂ (inspan i) j

  EP≡I : ∀ i l → (E ∙ P) i l ≡ Id k i l
  EP≡I i l = trans (dot-col (E i) (pivot-column R l))
    (trans (sym (dot-col (λ l′ → E i (pivot-column R l′)) l)) (unit R i (λ l′ → Id k l′ l)))

  rank-pivots : Solve.rank A ≡ k
  rank-pivots = ≤-antisym upper lower
    where
    upper : Solve.rank A ≤ k
    upper = ≤-trans (≤-reflexive (rank-cong A≡CE)) (≤-trans (Product.rank-productʳ C E) (rank≤columns C))
    I≡DAP : ∀ i l → Id k i l ≡ ((D ∙ A) ∙ P) i l
    I≡DAP i l = trans (sym (EP≡I i l)) (sum-cong-≋ (λ j → cong (_* P j l) (E≡DA i j)))
    lower : k ≤ Solve.rank A
    lower = ≤-trans (≤-reflexive (sym (rank-identity k)))
      (≤-trans (≤-reflexive (rank-cong I≡DAP)) (≤-trans (Product.rank-productʳ (D ∙ A) P) (rank-product D A)))

  rank-transpose≤ : Solve.rank (A ᵀ) ≤ Solve.rank A
  rank-transpose≤ = ≤-trans (≤-reflexive (rank-cong flip))
    (≤-trans (Product.rank-productʳ (E ᵀ) (C ᵀ)) (≤-trans (rank≤columns (E ᵀ)) (≤-reflexive (sym rank-pivots))))
    where
    flip : ∀ j r → (A ᵀ) j r ≡ ((E ᵀ) ∙ (C ᵀ)) j r
    flip j r = trans (A≡CE r j) (dot-sym (C r) (λ i → E i j))

-- Row rank equals column rank.
rank-transpose : ∀ {m n} (A : Matrix m n) → Solve.rank (A ᵀ) ≡ Solve.rank A
rank-transpose A = ≤-antisym (Split.rank-transpose≤ A)
  (≤-trans (≤-reflexive (rank-cong {M = A} {M′ = (A ᵀ) ᵀ} (λ i j → refl))) (Split.rank-transpose≤ (A ᵀ)))
