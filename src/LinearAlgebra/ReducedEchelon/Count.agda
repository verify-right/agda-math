{-# OPTIONS --safe --without-K #-}
-- Reduced echelon matrices over a q-element alphabet are counted by the
-- Gaussian binomial: RREF n k ≅ Fin [n, k]_q (`decode-code`, `code-decode`).
--
-- The bijection follows the q-Pascal rule
--   [n+1, k+1] = [n, k] + q^(k+1)·[n, k+1]
-- of `Combinatorics.QBinomial.binom`: a matrix with a new pivot column is
-- coded in the left summand, and a matrix with a new free column v ∈ F_q^(k+1)
-- in the right summand by the pair (v, rest) ∈ F_q^(k+1) × RREF n (k+1).
-- Matrices of rank 0 have only free columns with no entries, so there is
-- exactly one for each n; there is none of rank k + 1 with no columns.
-- With `LinearAlgebra.ReducedEchelon.unique`, distinct codes give distinct
-- row spaces. The other half of the classical count, that every
-- k-dimensional subspace is the row space of some reduced echelon matrix,
-- is not proved here.
-- Reference: G. E. Andrews, The Theory of Partitions, Addison–Wesley
--   1976, Chapter 3, Theorem 3.1 and its proof via echelon forms; R. P.
--   Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., CUP 2012,
--   Proposition 1.7.2.
-- Related: grh (lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207),
--   grh/src/Lib/General/Combinatorics.lean, `New.q_binomial_submodule`.
open import Data.Nat.Base using (ℕ)
module LinearAlgebra.ReducedEchelon.Count (q : ℕ) where

open import Data.Nat.Base using (zero; suc; _+_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; join; splitAt; combine; remQuot) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (splitAt-join; join-splitAt; remQuot-combine; combine-remQuot)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Algebra.Properties.Semiring.Exp ℕP.+-*-semiring using (_^_)
open import Combinatorics.QBinomial ℕP.+-*-commutativeSemiring q using (binom)
open import LinearAlgebra.ReducedEchelon.Shape (Fin q)

------------------------------------------------------------------------
-- Vectors: F_q^k ≅ Fin (q^k)

vec-code : ∀ k → Vec (Fin q) k → Fin (q ^ k)
vec-code zero [] = fzero
vec-code (suc k) (x ∷ v) = combine x (vec-code k v)

vec-decode : ∀ k → Fin (q ^ k) → Vec (Fin q) k
vec-decode zero _ = []
vec-decode (suc k) i = proj₁ (remQuot {q} (q ^ k) i) ∷ vec-decode k (proj₂ (remQuot {q} (q ^ k) i))

vec-decode-code : ∀ k v → vec-decode k (vec-code k v) ≡ v
vec-decode-code zero [] = refl
vec-decode-code (suc k) (x ∷ v) = cong₂ _∷_ (cong proj₁ e) (trans (cong (λ p → vec-decode k (proj₂ p)) e) (vec-decode-code k v))
  where e = remQuot-combine {n = q} {k = q ^ k} x (vec-code k v)

vec-code-decode : ∀ k i → vec-code k (vec-decode k i) ≡ i
vec-code-decode zero fzero = refl
vec-code-decode (suc k) i = trans (cong (combine (proj₁ (remQuot {q} (q ^ k) i))) (vec-code-decode k (proj₂ (remQuot {q} (q ^ k) i))))
  (combine-remQuot {q} (q ^ k) i)

------------------------------------------------------------------------
-- Reduced echelon matrices: RREF n k ≅ Fin [n, k]_q

code : ∀ {n k} → RREF n k → Fin (binom n k)
code [] = fzero
code (pivot {n} {k} E) = join (binom n k) (q ^ suc k * binom n (suc k)) (inj₁ (code E))
code (free {n} {zero} [] E) with n
... | zero = fzero
... | suc _ = fzero
code (free {n} {suc k} v E) = join (binom n k) (q ^ suc k * binom n (suc k)) (inj₂ (combine (vec-code (suc k) v) (code E)))

decode : ∀ n k → Fin (binom n k) → RREF n k
branch : ∀ n k → Fin (binom n k) ⊎ Fin (q ^ suc k * binom n (suc k)) → RREF (suc n) (suc k)

decode n zero _ = rank-zero-matrix n
  where
  rank-zero-matrix : ∀ n → RREF n zero
  rank-zero-matrix zero = []
  rank-zero-matrix (suc n) = free [] (rank-zero-matrix n)
decode (suc n) (suc k) i = branch n k (splitAt (binom n k) i)

branch n k (inj₁ a) = pivot (decode n k a)
branch n k (inj₂ b) = free (vec-decode (suc k) (proj₁ (remQuot {q ^ suc k} (binom n (suc k)) b))) (decode n (suc k) (proj₂ (remQuot {q ^ suc k} (binom n (suc k)) b)))

private
  -- There is exactly one matrix of rank 0 with n columns.
  rank-zero : ∀ {n} (E E′ : RREF n zero) → E ≡ E′
  rank-zero [] [] = refl
  rank-zero (free [] E) (free [] E′) = cong (free []) (rank-zero E E′)

  -- Fin (binom n 0) = Fin 1.
  only : ∀ n (i j : Fin (binom n zero)) → i ≡ j
  only zero fzero fzero = refl
  only (suc n) fzero fzero = refl

decode-code : ∀ {n k} (E : RREF n k) → decode n k (code E) ≡ E
decode-code {n} {zero} E = rank-zero _ E
decode-code (pivot {n} {k} E) = trans (cong (branch n k) (splitAt-join (binom n k) (q ^ suc k * binom n (suc k)) (inj₁ (code E))))
  (cong pivot (decode-code E))
decode-code (free {n} {suc k} v E) = trans (cong (branch n k) (splitAt-join (binom n k) (q ^ suc k * binom n (suc k)) (inj₂ (combine (vec-code (suc k) v) (code E)))))
  (cong₂ free (trans (cong (λ p → vec-decode (suc k) (proj₁ p)) e) (vec-decode-code (suc k) v))
              (trans (cong (λ p → decode n (suc k) (proj₂ p)) e) (decode-code E)))
  where e = remQuot-combine {n = q ^ suc k} {k = binom n (suc k)} (vec-code (suc k) v) (code E)

code-decode : ∀ n k (i : Fin (binom n k)) → code (decode n k i) ≡ i
code-branch : ∀ n k s → code (branch n k s) ≡ join (binom n k) (q ^ suc k * binom n (suc k)) s

code-decode n zero i = only n _ i
code-decode (suc n) (suc k) i = trans (code-branch n k (splitAt (binom n k) i)) (join-splitAt (binom n k) _ i)

code-branch n k (inj₁ a) = cong (λ x → join (binom n k) _ (inj₁ x)) (code-decode n k a)
code-branch n k (inj₂ b) = cong (λ x → join (binom n k) _ (inj₂ x))
  (trans (cong₂ combine (vec-code-decode (suc k) _) (code-decode n (suc k) _)) (combine-remQuot {q ^ suc k} (binom n (suc k)) b))
