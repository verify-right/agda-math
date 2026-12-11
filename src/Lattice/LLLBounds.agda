{-# OPTIONS --safe --without-K #-}
-- Gram–Schmidt length bounds for LLL-reduced bases (δ = 3/4).
--
-- If B is LLL-reduced (`Lattice.LLL.IsLLL`), then for consecutive indices
--   ‖b*ᵢ‖² ≤ 2·‖b*ᵢ₊₁‖²                                    (`consecutive`),
-- since ¾‖b*ᵢ‖² ≤ ‖b*ᵢ₊₁‖² + μ²‖b*ᵢ‖² and μ² ≤ ¼. By induction,
--   ‖b*₀‖² ≤ 2^j·‖b*ⱼ‖²                                     (`first-vector`).
-- As b₀ = b*₀, this is the LLL approximation bound ‖b₀‖² ≤ 2^j‖b*ⱼ‖² for
-- every j. Combined with λ₁(L)² ≥ minⱼ ‖b*ⱼ‖² (not formalized here) it
-- gives ‖b₀‖² ≤ 2^(k−1)·λ₁(L)².
-- Reference: Lenstra, Lenstra, Lovász, "Factoring polynomials with
-- rational coefficients", Math. Ann. 261 (1982), (1.7)–(1.8);
-- Galbraith, Mathematics of Public Key Cryptography, Lemma 17.4.2.
module Lattice.LLLBounds where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<; toℕ<n)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; ½; _/_; _≤_; _*_; _+_; -_; ∣_∣)
import Data.Rational.Properties as QP
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as ZP
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Lattice.LLL using (norm²; coeff; IsLLL)
open import Lattice.Rational using (self-nonneg; square-nonnegative; gram-schmidt; embed)
open import Data.Product.Base using (proj₁; proj₂)
open QP.≤-Reasoning

private
  ¾ ¼ : ℚ
  ¾ = + 3 / 4
  ¼ = + 1 / 4

  -- μ² ≤ ¼ when |μ| ≤ ½.
  square-small : ∀ μ → ∣ μ ∣ ≤ ½ → μ * μ ≤ ¼
  square-small μ h = begin
    μ * μ ≡⟨ P.sym (QP.0≤p⇒∣p∣≡p (square-nonnegative μ)) ⟩
    ∣ μ * μ ∣ ≡⟨ QP.∣p*q∣≡∣p∣*∣q∣ μ μ ⟩
    ∣ μ ∣ * ∣ μ ∣ ≤⟨ QP.*-monoˡ-≤-nonNeg ∣ μ ∣ {{QP.∣-∣-nonNeg μ}} h ⟩
    ∣ μ ∣ * ½ ≤⟨ QP.*-monoʳ-≤-nonNeg ½ h ⟩
    ½ * ½ ≡⟨⟩
    ¼ ∎

  -- ¾N ≤ M + μ²N, μ² ≤ ¼, N ≥ 0  ⇒  N ≤ 2M.
  halve : ∀ N M μ → 0ℚ ≤ N → μ * μ ≤ ¼ → ¾ * N ≤ M + μ * μ * N → N ≤ (+ 2 / 1) * M
  halve N M μ N≥0 small lov = begin
    N ≡⟨ e₁ N ⟩
    (+ 2 / 1) * (¾ * N + - (¼ * N)) ≤⟨ QP.*-monoˡ-≤-nonNeg (+ 2 / 1) (QP.+-monoˡ-≤ (- (¼ * N)) (QP.≤-trans lov
        (QP.+-monoʳ-≤ M (QP.*-monoʳ-≤-nonNeg N {{ℚ.nonNegative N≥0}} small)))) ⟩
    (+ 2 / 1) * (M + ¼ * N + - (¼ * N)) ≡⟨ P.cong ((+ 2 / 1) *_) (e₂ M N) ⟩
    (+ 2 / 1) * M ∎
    where
    e₁ : ∀ N → N ≡ (+ 2 / 1) * (¾ * N + - (¼ * N))
    e₁ = solve-∀
    e₂ : ∀ M N → M + ¼ * N + - (¼ * N) ≡ M
    e₂ = solve-∀

module _ {k n : ℕ} (B : Matrix k n) (lll : IsLLL B) where

  consecutive : ∀ i j → toℕ j ≡ suc (toℕ i) → norm² B i ≤ (+ 2 / 1) * norm² B j
  consecutive i j e = halve (norm² B i) (norm² B j) (coeff B j i) (self-nonneg (gram-schmidt (embed B) i))
    (square-small (coeff B j i) (proj₁ lll j i (P.subst (toℕ i ℕ.<_) (P.sym e) (NP.n<1+n (toℕ i)))))
    (proj₂ lll i j e)

-- 2^m in ℚ.
pow2 : ℕ → ℚ
pow2 zero = ℚ.1ℚ
pow2 (suc m) = (+ 2 / 1) * pow2 m

private
  pow2-nonneg : ∀ m → 0ℚ ≤ pow2 m
  pow2-nonneg zero = QP.nonNegative⁻¹ ℚ.1ℚ
  pow2-nonneg (suc m) = QP.≤-trans (QP.≤-reflexive (P.sym (QP.*-zeroʳ (+ 2 / 1))))
    (QP.*-monoˡ-≤-nonNeg (+ 2 / 1) (pow2-nonneg m))

  regroup : ∀ p M → p * ((+ 2 / 1) * M) ≡ (+ 2 / 1) * p * M
  regroup = solve-∀

module _ {k n : ℕ} (B : Matrix (suc k) n) (lll : IsLLL B) where

  first-vector : ∀ m (j : Fin (suc k)) → toℕ j ≡ m → norm² B zero ≤ pow2 m * norm² B j
  first-vector zero zero P.refl = QP.≤-reflexive (P.sym (QP.*-identityˡ (norm² B zero)))
  first-vector (suc m) j e = begin
    norm² B zero ≤⟨ first-vector m i (toℕ-fromℕ< m<) ⟩
    pow2 m * norm² B i ≤⟨ QP.*-monoˡ-≤-nonNeg (pow2 m) {{ℚ.nonNegative (pow2-nonneg m)}}
                           (consecutive B lll i j (P.trans e (P.cong suc (P.sym (toℕ-fromℕ< m<))))) ⟩
    pow2 m * ((+ 2 / 1) * norm² B j) ≡⟨ regroup (pow2 m) (norm² B j) ⟩
    pow2 (suc m) * norm² B j ∎
    where
    m< : m ℕ.< suc k
    m< = NP.<-trans (NP.n<1+n m) (P.subst (ℕ._< suc k) e (toℕ<n j))
    i = fromℕ< m<

  -- ‖b₀‖² = ‖b*₀‖² ≤ 2^j·‖b*ⱼ‖².
  first-vector-bound : ∀ j → norm² B zero ≤ pow2 (toℕ j) * norm² B j
  first-vector-bound j = first-vector (toℕ j) j P.refl
