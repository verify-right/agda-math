{-# OPTIONS --safe --without-K #-}
-- The Gram determinant as a sum of squared minors.
--
-- For a d × k matrix A over a commutative ring,
--   det(AAᵀ) = Σ_S det(A^S)²                               (`gram`),
-- summed over the increasing words S in Fin k (the d-element column sets),
-- where A^S has the columns s₁, …, s_d of A. This is Cauchy–Binet with
-- B = Aᵀ: the row minor B_S is (A^S)ᵀ, which has the same determinant.
-- Over an ordered ring every summand is a square, so det(AAᵀ) ≥ 0.
-- Specialization of `Matrix.CauchyBinet.cauchy-binet`; reference for the
--   formula: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea,
--   1959, Chapter I, §2 (Binet–Cauchy formula).
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/LinearAlgebra/MinorProducts.lean, the
--   Cauchy–Binet step |det(ZᴴZ)| = Σ_U |det Z_U|² inside the proof of
--   `New.sum_norm_det_fromCols_sq_le` (complex conjugate-transpose form;
--   here the transpose form over a commutative ring).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.GramDeterminant {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; map; lookup; tabulate)
open import Data.Vec.Properties using (lookup-map; tabulate∘lookup)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Determinant R
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Matrix.CauchyBinet R

private
  variable k d : ℕ

-- The rows of Aᵀ, indexed by the columns of A.
transposed : Vec (Row k) d → Fin k → Row d
transposed rs l j = lookup rs j l

private
  D-lookup : ∀ {n} (v : Vec (Row n) n) → D v ≈ det (lookup v)
  D-lookup v = reflexive (P.cong D (P.sym (tabulate∘lookup v)))

  minor-transpose : (rs : Vec (Row k) d) (S : Vec (Fin k) d) → D (map (transposed rs) S) ≈ D (map (restrict S) rs)
  minor-transpose {d = d} rs S = begin
    D (map (transposed rs) S)
      ≈⟨ D-lookup (map (transposed rs) S) ⟩
    det (lookup (map (transposed rs) S))
      ≈⟨ det-cong (λ i j → reflexive (P.trans (P.cong (λ r → r j) (lookup-map i (transposed rs) S))
                                             (P.cong (λ r → r i) (P.sym (lookup-map j (restrict S) rs))))) ⟩
    det (λ i j → lookup (map (restrict S) rs) j i)
      ≈⟨ det-transpose (lookup (map (restrict S) rs)) ⟩
    det (lookup (map (restrict S) rs))
      ≈⟨ D-lookup (map (restrict S) rs) ⟨
    D (map (restrict S) rs) ∎

gram : (rs : Vec (Row k) d) →
  D (rows-times rs (transposed rs)) ≈ box {m = k} {d = d} (λ S → increasing-weight S * (D (map (restrict S) rs) * D (map (restrict S) rs)))
gram {k = k} {d = d} rs = trans (cauchy-binet rs (transposed rs))
  (box-cong {d = d} (λ S → *-congˡ (*-congʳ (minor-transpose rs S))))
