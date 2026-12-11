{-# OPTIONS --safe --without-K #-}
-- Reduction of block expansions modulo a geometric sum.
--
-- In a commutative ring let t be any element and G_p(t) = Σ_{i<p} tⁱ.
-- For x₀, …, x_k (p = k + 1),
--
--   Σ_{i≤k} tⁱ xᵢ ≈ Σ_{i<k} tⁱ (xᵢ − x_k) + x_k · G_{k+1}(t)   (`top-reduction`).
--
-- In R[X] with t = X^h, h = p^(e−1), and deg xᵢ < h, the left side is an
-- arbitrary polynomial of degree < p^e written in p blocks, and
-- G_p(X^h) = Φ_{p^e}(X). So the residue modulo Φ_{p^e} has the blocks
-- xᵢ − x_{p−1}: the top half of the block matrix (1.2) of Mahatab–Sampath,
-- arXiv:1401.7696v3, Lemma 2.5. The bottom half (residue Σ xᵢ modulo
-- X^h − 1, hence modulo every Φ_d with d | h) is
-- `NumberTheory.GeometricSum.homogenize-divides` with F = t.
-- Together with `Algebra.PrimePowerBlock.Blocks.block-diagonal` these
-- give the diagonal equivalence A_{p^e} ~ I ⊕ p·A_{p^(e−1)} (Theorem 2.6),
-- modulo uniqueness of remainders of monic division.
open import Algebra.Bundles using (CommutativeRing)
module NumberTheory.CyclotomicBlockReduction {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; suc)
open import Data.Integer.Base using (+_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Definitions.RawMagma *-rawMagma using (_∣_; _,_)
open import Algebra.RangeSum semiring using (sum; sum-cong; sum-+; sum-scaleˡ; sum-last)
open import NumberTheory.GeometricSum R using (geom)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; _:-_; :-_; con)

top-reduction : ∀ k t (x : ℕ → Carrier) →
  sum (suc k) (λ i → t ^ i * x i)
    ≈ sum k (λ i → t ^ i * (x i - x k)) + x k * geom t (suc k)
top-reduction k t x = begin
  sum (suc k) (λ i → t ^ i * x i)
    ≈⟨ sum-last k _ ⟩
  S + t ^ k * x k
    ≈⟨ solve 4 (λ s g a z → s :+ a :* z := (s :- z :* g) :+ z :* (g :+ a)) refl S (geom t k) (t ^ k) (x k) ⟩
  (S - x k * geom t k) + x k * (geom t k + t ^ k)
    ≈⟨ +-cong (sym D) (*-congˡ (sym (sum-last k _))) ⟩
  sum k (λ i → t ^ i * (x i - x k)) + x k * geom t (suc k)
    ∎
  where
  S = sum k (λ i → t ^ i * x i)
  -- Σ tⁱ(xᵢ − z) ≈ Σ tⁱxᵢ − z·G_k(t)
  D : sum k (λ i → t ^ i * (x i - x k)) ≈ S - x k * geom t k
  D = begin
    sum k (λ i → t ^ i * (x i - x k))
      ≈⟨ sum-cong k (λ i → solve 3 (λ a y z → a :* (y :- z) := a :* y :+ (:- z) :* a) refl (t ^ i) (x i) (x k)) ⟩
    sum k (λ i → t ^ i * x i + (- x k) * t ^ i)
      ≈⟨ sum-+ k _ _ ⟩
    S + sum k (λ i → (- x k) * t ^ i)
      ≈⟨ +-congˡ (sum-scaleˡ k (- x k) _) ⟩
    S + (- x k) * geom t k
      ≈⟨ solve 3 (λ s z g → s :+ (:- z) :* g := s :- z :* g) refl S (x k) (geom t k) ⟩
    S - x k * geom t k
      ∎

-- G_{k+1}(t) divides the difference between the block expansion and its
-- reduced form.
top-divides : ∀ k t (x : ℕ → Carrier) →
  geom t (suc k) ∣ sum (suc k) (λ i → t ^ i * x i) - sum k (λ i → t ^ i * (x i - x k))
top-divides k t x = x k , (begin
  x k * geom t (suc k)
    ≈⟨ solve 2 (λ r q → q := (r :+ q) :- r) refl (sum k (λ i → t ^ i * (x i - x k))) _ ⟩
  (r + x k * geom t (suc k)) - r
    ≈⟨ +-congʳ (sym (top-reduction k t x)) ⟩
  sum (suc k) (λ i → t ^ i * x i) - r
    ∎)
  where r = sum k (λ i → t ^ i * (x i - x k))
