{-# OPTIONS --safe --without-K #-}
-- The Cayley–Hamilton theorem over a commutative ring.
--
-- For A ∈ Mat_n(R) let C be the matrix over R[X] with
--   C_ij = δ_ij·X − a_ji      (C = XI − Aᵀ),
-- and χ = det C, the characteristic polynomial (det(XI − Aᵀ) = det(XI − A)
-- by `Matrix.Determinant.Transpose`). Then χ(A) = 0 (`cayley-hamilton`).
-- Proof (the determinant trick): work in R[A] (`Matrix.Evaluation.atA`),
-- where polynomials are equal when their values at A are. The columns of
-- C(A) cancel: Σ_i C_ij(A)_il = a_jl − a_jl = 0 (`column-sum`). With the
-- adjugate over R[A], (C·adj C)_ik = δ_ik·χ (`Matrix.Adjugate`), so
--   χ(A)_kc = Σ_i ((C·adj C)_ik)(A)_ic = Σ_j Σ_l (Σ_i C_ij(A)_il)·adj_jk(A)_lc = 0.
-- No division, eigenvalues or field structure are used.
-- Corollary (`coprime-inverse`): if 1 = s·p + t·χ then s(A) is a left
-- inverse of p(A) (one direction of grh-lean `isUnit_aeval_iff_isCoprime`,
-- grh/src/Lib/General/LinearAlgebra/MatrixPolynomials.lean, 72fead1).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter XIV, §3, Theorem 3.1; the determinant trick as in
--   M. F. Atiyah, I. G. Macdonald, Introduction to Commutative Algebra,
--   Proposition 2.4.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `Matrix.aeval_self_charpoly` (Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
module Matrix.CayleyHamilton {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  {n : ℕ} (A : Fin n → Fin n → R)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityˡ; +-identityʳ; zeroˡ; zeroʳ) renaming (*-comm to *-commᴿ)
open import Matrix.Evaluation isRing A
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using () renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (sum; sum-cong-≋; ∑-comm; *-distribʳ-sum)
open import Matrix.Base (CommutativeRing.semiring Ring) using (delta-left; delta-right; sum-zero)
import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring atA) as SumA
import Matrix.Base (CommutativeRing.semiring atA) as MA
import Matrix.Determinant atA as DetA
import Matrix.Adjugate atA as AdjA
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)

-- C = XI − Aᵀ over R[X].
C : Fin n → Fin n → Poly
C i j = (- A j i) ∷ I i j ∷ []

χ : Poly
χ = DetA.det C

------------------------------------------------------------------------
-- Auxiliary facts.

private
  I-diag : ∀ {m} (k : Fin m) → I k k ≡ 1#
  I-diag fzero = refl
  I-diag (fsuc k) = I-diag k

  I-off : ∀ {m} (i k : Fin m) → i P.≢ k → I i k ≡ 0#
  I-off fzero fzero ne = Data.Empty.⊥-elim (ne refl)
    where import Data.Empty
  I-off fzero (fsuc k) _ = refl
  I-off (fsuc i) fzero _ = refl
  I-off (fsuc i) (fsuc k) ne = I-off i k (λ e → ne (cong fsuc e))

  -- Values of sums of polynomials.
  ev-sum : ∀ {m} (f : Fin m → Poly) i c → ev (SumA.sum {m} f) i c ≡ sum {m} (λ j → ev (f j) i c)
  ev-sum {zero} f i c = refl
  ev-sum {suc m} f i c = trans (ev-+ (f fzero) (SumA.sum {m} (λ j → f (fsuc j))) i c) (cong (λ v → ev (f fzero) i c + v) (ev-sum (λ j → f (fsuc j)) i c))

  -- Entries of C(A): (C_ij)(A)_il = −a_ji·δ_il + δ_ij·a_il.
  ev-C : ∀ i j l → ev (C i j) i l ≡ (- A j i) * I i l + I i j * A i l
  ev-C i j l = cong (λ v → (- A j i) * I i l + v) (trans (sum-cong-≋ {n} (λ m → cong (A i m *_) (inner m)))
    (trans (sum-cong-≋ {n} (λ m → solve 3 (λ a δ e → a :* (δ :* e) := δ :* (a :* e)) refl (A i m) (I i j) (I m l)))
    (trans (sym (Algebra.Properties.Semiring.Sum.*-distribˡ-sum (CommutativeRing.semiring Ring) {n} (I i j) (λ m → A i m * I m l)))
    (cong (λ v → I i j * v) (delta-right l (A i))))))
    where
    import Algebra.Properties.Semiring.Sum
    inner : ∀ m → ev (I i j ∷ []) m l ≡ I i j * I m l
    inner m = trans (cong (λ v → I i j * I m l + v) (trans (sum-cong-≋ {n} (λ x → zeroʳ (A m x))) (sum-zero n))) (+-identityʳ _)

-- The columns of C(A) cancel.
column-sum : ∀ j l → sum {n} (λ i → ev (C i j) i l) ≡ 0#
column-sum j l = trans (sum-cong-≋ {n} (λ i → ev-C i j l))
  (trans (Algebra.Properties.Semiring.Sum.∑-distrib-+ (CommutativeRing.semiring Ring) {n} (λ i → (- A j i) * I i l) (λ i → I i j * A i l))
  (trans (cong₂ _+_ (delta-right l (λ i → - A j i)) (trans (sum-cong-≋ {n} (λ i → *-commᴿ (I i j) (A i l))) (delta-right j (λ i → A i l))))
  (solve 1 (λ x → (:- x) :+ x := con (+ 0)) refl (A j l))))
  where import Algebra.Properties.Semiring.Sum

------------------------------------------------------------------------
-- The theorem.

private
  -- Row i of the value of (C·adj C)_ik is δ_ik times row k of χ(A).
  adj-entry : ∀ i k c → ev ((C MA.· AdjA.adj C) i k) i c ≡ I i k * ev χ k c
  adj-entry i k c with i ≟ k
  ... | yes refl = trans (AdjA.adjugate-diagonal C i i c) (trans (sym (*-identityˡ′ _)) (cong (_* ev χ i c) (sym (I-diag i))))
    where *-identityˡ′ = CommutativeRing.*-identityˡ Ring
  ... | no ne = trans (AdjA.adjugate-off C i k ne i c) (trans (sym (zeroˡ (ev χ k c))) (cong (_* ev χ k c) (sym (I-off i k ne))))

cayley-hamilton : ev χ ≋ O
cayley-hamilton k c = begin≡
  where
  adjC = AdjA.adj C
  term : Fin n → Fin n → Fin n → R
  term i j l = ev (C i j) i l * ev (adjC j k) l c
  step₁ : ev χ k c ≡ sum {n} (λ i → I i k * ev χ k c)
  step₁ = sym (trans (sum-cong-≋ {n} (λ i → *-commᴿ (I i k) (ev χ k c))) (delta-right k (λ _ → ev χ k c)))
  step₂ : ∀ i → I i k * ev χ k c ≡ sum {n} (λ j → sum {n} (λ l → term i j l))
  step₂ i = trans (sym (adj-entry i k c)) (trans (ev-sum (λ j → C i j *ₚ adjC j k) i c)
    (sum-cong-≋ {n} (λ j → ev-* (C i j) (adjC j k) i c)))
  regroup : sum {n} (λ i → sum {n} (λ j → sum {n} (λ l → term i j l)))
          ≡ sum {n} (λ j → sum {n} (λ l → sum {n} (λ i → ev (C i j) i l) * ev (adjC j k) l c))
  regroup = trans (∑-comm {n} {n} (λ i j → sum {n} (λ l → term i j l)))
    (sum-cong-≋ {n} (λ j → trans (∑-comm {n} {n} (λ i l → term i j l))
      (sum-cong-≋ {n} (λ l → sym (*-distribʳ-sum {n} (ev (adjC j k) l c) (λ i → ev (C i j) i l))))))
  vanish : sum {n} (λ j → sum {n} (λ l → sum {n} (λ i → ev (C i j) i l) * ev (adjC j k) l c)) ≡ 0#
  vanish = trans (sum-cong-≋ {n} (λ j → trans (sum-cong-≋ {n} (λ l → trans (cong (_* ev (adjC j k) l c) (column-sum j l)) (zeroˡ _))) (sum-zero n)))
    (sum-zero n)
  begin≡ : ev χ k c ≡ O k c
  begin≡ = trans step₁ (trans (sum-cong-≋ {n} step₂) (trans regroup vanish))

------------------------------------------------------------------------
-- Polynomials coprime to χ are invertible at A.

open import Algebra.Polynomial.Congruence isRing using (Coprime; bezout-data)

-- 1 = s·p + t·χ gives s(A)·p(A) = I, since χ(A) = 0.
coprime-inverse : ∀ {p} (B : Coprime p χ) → ev (Coprime.s B) ∙ ev p ≋ I
coprime-inverse {p} (bezout-data s t e) i j = sym (begin≡)
  where
  begin≡ : I i j ≡ (ev s ∙ ev p) i j
  begin≡ = trans (sym (trans (ev-const 1# i j) (CommutativeRing.*-identityˡ Ring (I i j))))
    (trans (ev-cong e i j) (trans (ev-+ (s *ₚ p) (t *ₚ χ) i j)
    (trans (cong₂ _+_ (ev-* s p i j) (trans (ev-* t χ i j) (trans (sum-cong-≋ {n} (λ l → trans (cong (ev t i l *_) (cayley-hamilton l j)) (zeroʳ _))) (sum-zero n))))
    (+-identityʳ _))))
