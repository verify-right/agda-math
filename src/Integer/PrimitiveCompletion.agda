{-# OPTIONS --safe --without-K #-}
-- Completing a primitive integer vector to a unimodular matrix.
--
-- v ∈ ℤⁿ⁺¹ is primitive when some integer combination of its entries is 1
-- (a Bézout certificate c with Σ cᵢvᵢ = 1). Then v is the first column of
-- an invertible integer matrix (`complete`). Proof: the Hermite normal form
-- of the column v is U·v = (g, 0, …, 0)ᵀ with g > 0 (`Integer.Hermite`);
-- the certificate gives (c·U⁻¹)₀·g = 1, so g = 1 and v = U⁻¹e₁, the first
-- column of U⁻¹. Equivalently, v extends to a basis of ℤⁿ⁺¹.
-- Reference: M. Newman, Integral Matrices, Academic Press, 1972,
--   Theorem II.1 (a primitive vector is a column of a unimodular matrix).
-- Related: grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/LinearAlgebra/TensorChains.lean,
--   `New.exists_GL_smul_single` (field and unit-entry version; see
--   `Matrix.UnitColumn`).
module Integer.PrimitiveCompletion where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Equivalence ZP.+-*-commutativeRing
open import Integer.Hermite using (hermite; Hermite; no-rows; no-cols; zero-column; pivot-row; Result)

-- An invertible matrix whose first column is v.
record Completion {n} (v : Matrix (suc n) 1) : Set where
  field
    M : Matrix (suc n) (suc n)
    invertible : Invertible M
    first-column : ∀ i → M i zero ≡ v i zero

private
  -- (c·v) = (c·W)·H when v = W·H.
  through : ∀ {n} (c : Fin (suc n) → ℤ) (W : Matrix (suc n) (suc n)) (H : Matrix (suc n) 1) →
    sum (λ i → c i ℤ.* (W · H) i zero) ≡ sum (λ l → sum (λ i → c i ℤ.* W i l) ℤ.* H l zero)
  through {n} c W H = trans (sum-cong-≋ {suc n} (λ i → *-distribˡ-sum {suc n} (c i) (λ l → W i l ℤ.* H l zero)))
    (trans (∑-comm {suc n} {suc n} (λ i l → c i ℤ.* (W i l ℤ.* H l zero)))
    (sum-cong-≋ {suc n} (λ l → trans (sum-cong-≋ {suc n} (λ i → sym (ZP.*-assoc (c i) (W i l) (H l zero))))
      (sym (*-distribʳ-sum {suc n} (H l zero) (λ i → c i ℤ.* W i l))))))

  sum-tail-zero : ∀ {n} (f : Fin (suc n) → ℤ) → (∀ i → f (suc i) ≡ + 0) → sum f ≡ f zero
  sum-tail-zero {n} f z = trans (cong (λ u → f zero ℤ.+ u) (trans (sum-cong-≋ {n} z) (sum-zero n))) (ZP.+-identityʳ _)

  -- x·(1 + d) = 1 forces d = 0.
  unit-pivot : ∀ x d → x ℤ.* + suc d ≡ + 1 → d ≡ 0
  unit-pivot x d e = NP.suc-injective (Data.Nat.Divisibility.∣1⇒≡1 (Signed.∣⇒∣ᵤ (Signed.divides x (sym e))))
    where import Data.Nat.Divisibility
          import Data.Integer.Divisibility.Signed as Signed

complete : ∀ {n} (v : Matrix (suc n) 1) (c : Fin (suc n) → ℤ) → sum (λ i → c i ℤ.* v i zero) ≡ + 1 → Completion v
complete {n} v c bezout with hermite v
... | record { H = H ; row-equivalent = re ; normal = normal } = finish normal
  where
  U₀ = RowEquivalent.U re
  Ui = RowEquivalent.U-invertible re
  W = Invertible.inverse Ui
  -- v = W·H.
  v≋ : ∀ i → v i zero ≡ (W · H) i zero
  v≋ i = sym (trans (·-cong {A = W} {A′ = W} (λ _ _ → refl) (≋-sym (RowEquivalent.row-certificate re)) i zero)
    (trans (sym (·-assoc W U₀ v i zero)) (trans (·-cong {B = v} {B′ = v} (Invertible.left Ui) (λ _ _ → refl) i zero) (·-identityˡ v i zero))))
  cW = λ l → sum (λ i → c i ℤ.* W i l)
  key : sum (λ l → cW l ℤ.* H l zero) ≡ + 1
  key = trans (sym (through c W H)) (trans (sum-cong-≋ {suc n} (λ i → cong (λ u → c i ℤ.* u) (sym (v≋ i)))) bezout)
  finish : ∀ {ps} → Hermite H ps → Completion v
  finish (zero-column zs _) = ⊥-elim (one≢zero (trans (sym key) (trans (sum-cong-≋ {suc n} (λ l → trans (cong (λ u → cW l ℤ.* u) (zs l)) (ZP.*-zeroʳ (cW l)))) (sum-zero (suc n)))))
    where one≢zero : + 1 E.≢ + 0
          one≢zero ()
  finish (pivot-row d h₀ below _ _) = record
    { M = W
    ; invertible = record { inverse = U₀ ; left = Invertible.right Ui ; right = Invertible.left Ui }
    ; first-column = λ i → sym (trans (v≋ i) (trans (sum-tail-zero (λ l → W i l ℤ.* H l zero) (λ l → trans (cong (λ u → W i (suc l) ℤ.* u) (below l)) (ZP.*-zeroʳ (W i (suc l)))))
        (trans (cong (λ u → W i zero ℤ.* u) (trans h₀ (cong (λ k → + suc k) d≡0))) (ZP.*-identityʳ _)))) }
    where
    d≡0 : d ≡ 0
    d≡0 = unit-pivot (cW zero) d (trans (cong (λ u → cW zero ℤ.* u) (sym h₀)) (trans (sym (sum-tail-zero (λ l → cW l ℤ.* H l zero)
      (λ l → trans (cong (λ u → cW (suc l) ℤ.* u) (below l)) (ZP.*-zeroʳ (cW (suc l)))))) key))
