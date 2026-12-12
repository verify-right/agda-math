{-# OPTIONS --safe --without-K #-}
-- Independently checkable rank certificates over a finite field.
--
-- A certificate that A (m × n) has rank r consists of
--   * a factorization A = C·E through r dimensions (C is m × r), which
--     gives rank A ≤ rank C ≤ r (`ImageCount.Product.rank-productʳ`,
--     `RankTranspose.rank≤columns`);
--   * rows T and columns S with det A[T, S] ≠ 0, which gives r ≤ rank A
--     (`RankMinors.Minors.nonzero⇒≤rank`).
-- Checking needs only matrix products and one r × r determinant
-- (`check`). Every matrix has a certificate for its rank (`certificate`):
-- the split factorization and the minor of `RankMinors`.
-- Related: OpenAI math (pinned 2c4c41b),
--   lean/OAI/NumberTheory/Transcendence/Shared/Rank.lean (rank via
--   factorizations and minors).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankCertificate {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-antisym)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (sym)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank-cong; rank≤columns; module Split)
open import LinearAlgebra.RankMinors isField inverse nontrivial using (minor; module Minors)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (0#)

record Certificate {m n} (A : Matrix m n) (r : ℕ) : Set where
  field
    C : Matrix m r
    E : Matrix r n
    factors : ∀ i j → A i j ≡ (C ∙ E) i j
    rows : Vec (Fin m) r
    columns : Vec (Fin n) r
    nonzero : minor A rows columns ≢ 0#

check : ∀ {m n} {A : Matrix m n} {r} → Certificate A r → Solve.rank A ≡ r
check {A = A} c = ≤-antisym
  (≤-trans (≤-reflexive (rank-cong factors)) (≤-trans (Product.rank-productʳ C E) (rank≤columns C)))
  (Minors.nonzero⇒≤rank A rows columns nonzero)
  where open Certificate c

certificate : ∀ {m n} (A : Matrix m n) → Certificate A (Split.k A)
certificate A = record
  { C = Split.C A ; E = Split.E A ; factors = Split.A≡CE A
  ; rows = proj₁ (Minors.nonzero-minor A)
  ; columns = proj₁ (proj₂ (Minors.nonzero-minor A))
  ; nonzero = proj₂ (proj₂ (Minors.nonzero-minor A)) }
