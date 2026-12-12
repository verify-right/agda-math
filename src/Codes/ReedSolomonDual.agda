{-# OPTIONS --safe --without-K #-}
-- Parity checks of Reed–Solomon codes from residue sums.
--
-- Let x₀, …, x_m be evaluation points with invertible differences and
-- Lagrange weights wᵢ = ∏_{j≠i} (xᵢ − xⱼ)⁻¹ (`Algebra.ResidueSum.weight`).
-- For every polynomial p of degree ≤ d and every j with d ℕ.+ j < m,
--   Σᵢ wᵢ·xᵢʲ·p(xᵢ) = 0                                          (`syndrome-zero`).
-- So the m − d vectors (wᵢxᵢʲ)ᵢ, j < m − d, are parity checks of the
-- Reed–Solomon code {(p(x₀), …, p(x_m)) : deg p ≤ d}: its dual is a
-- generalized Reed–Solomon code, and for a received word r = c + e the
-- syndromes Σᵢ wᵢxᵢʲrᵢ depend only on the error e (`syndrome-error`).
-- Proof: exchange the sums and use Σᵢ wᵢxᵢᵏ = 0 for k < m
-- (`Algebra.ResidueSum.power-sums`).
-- Reference: MacWilliams–Sloane, The Theory of Error-Correcting Codes
-- (1977), Ch. 10 §8 (GRS codes and their duals); R. M. Roth, Introduction
-- to Coding Theory (2006), Proposition 5.2.
open import Algebra.Bundles using (CommutativeRing)
module Codes.ReedSolomonDual {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Nat.Base as ℕ using (ℕ; _<_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (proj₁)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Definitions.RawSemiring (Algebra.Bundles.Semiring.rawSemiring semiring) using (_^_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-comm; ∑-distrib-+)
open import Algebra.Properties.Semiring.Exp semiring using (^-homo-*)
open import Ring.IntegerSolver R using (solve; _:*_; _:=_)
open import Algebra.ResidueSum R using (weight; T; Inverses; power-sums; eval)
import Algebra.Bundles

-- The j-th syndrome of a word r.
syndrome : ∀ {n} → (Fin n → Carrier) → (Fin n → Fin n → Carrier) → ℕ → (Fin n → Carrier) → Carrier
syndrome x ι j r = sum (λ i → weight ι i * (x i ^ j * r i))

private
  sum-zero : ∀ {n} (g : Fin n → Carrier) → (∀ k → g k ≈ 0#) → sum g ≈ 0#
  sum-zero {ℕ.zero} g h = refl
  sum-zero {ℕ.suc n} g h = trans (+-cong (h Data.Fin.Base.zero) (sum-zero (λ k → g (Data.Fin.Base.suc k)) (λ k → h (Data.Fin.Base.suc k)))) (+-identityˡ 0#)
    where import Data.Fin.Base

module _ {m} (x : Fin (ℕ.suc m) → Carrier) ι (inv : Inverses x ι) where

  syndrome-zero : ∀ (cs : ℕ → Carrier) d j → d ℕ.+ j < m → syndrome x ι j (λ i → eval cs d (x i)) ≈ 0#
  syndrome-zero cs d j lt = begin
    sum (λ i → weight ι i * (x i ^ j * eval cs d (x i)))
      ≈⟨ sum-cong-≋ {ℕ.suc m} (λ i → trans (*-congˡ (*-distribˡ-sum {ℕ.suc d} (x i ^ j) (λ k → cs (toℕ k) * x i ^ toℕ k))) (*-distribˡ-sum {ℕ.suc d} (weight ι i) (λ k → x i ^ j * (cs (toℕ k) * x i ^ toℕ k)))) ⟩
    sum (λ i → sum {ℕ.suc d} (λ k → weight ι i * (x i ^ j * (cs (toℕ k) * x i ^ toℕ k))))
      ≈⟨ ∑-comm {ℕ.suc m} {ℕ.suc d} (λ i k → weight ι i * (x i ^ j * (cs (toℕ k) * x i ^ toℕ k))) ⟩
    sum {ℕ.suc d} (λ k → sum (λ i → weight ι i * (x i ^ j * (cs (toℕ k) * x i ^ toℕ k))))
      ≈⟨ sum-cong-≋ {ℕ.suc d} (λ k → trans (sum-cong-≋ {ℕ.suc m} (λ i → term k i)) (sym (*-distribˡ-sum {ℕ.suc m} (cs (toℕ k)) (λ i → x i ^ (toℕ k ℕ.+ j) * weight ι i)))) ⟩
    sum {ℕ.suc d} (λ k → cs (toℕ k) * T (toℕ k ℕ.+ j) x ι)
      ≈⟨ sum-zero {ℕ.suc d} (λ k → cs (toℕ k) * T (toℕ k ℕ.+ j) x ι) (λ k → trans (*-congˡ (proj₁ (power-sums m x ι inv) (toℕ k ℕ.+ j) (bound k))) (zeroʳ _)) ⟩
    0# ∎
    where
    term : ∀ k i → weight ι i * (x i ^ j * (cs (toℕ k) * x i ^ toℕ k)) ≈ cs (toℕ k) * (x i ^ (toℕ k ℕ.+ j) * weight ι i)
    term k i = trans (solve 4 (λ w a c b → w :* (a :* (c :* b)) := c :* ((b :* a) :* w)) refl (weight ι i) (x i ^ j) (cs (toℕ k)) (x i ^ toℕ k))
      (*-congˡ (*-congʳ (sym (^-homo-* (x i) (toℕ k) j))))
    bound : ∀ (k : Fin (ℕ.suc d)) → toℕ k ℕ.+ j < m
    bound k = NP.≤-<-trans (NP.+-monoˡ-≤ j (NP.≤-pred (toℕ<n k))) lt

  -- Syndromes are additive, so codeword components drop out.
  syndrome-error : ∀ (cs : ℕ → Carrier) d j → d ℕ.+ j < m → (e : Fin (ℕ.suc m) → Carrier) →
    syndrome x ι j (λ i → eval cs d (x i) + e i) ≈ syndrome x ι j e
  syndrome-error cs d j lt e = begin
    sum (λ i → weight ι i * (x i ^ j * (eval cs d (x i) + e i)))
      ≈⟨ sum-cong-≋ {ℕ.suc m} (λ i → trans (*-congˡ (distribˡ (x i ^ j) (eval cs d (x i)) (e i))) (distribˡ (weight ι i) (x i ^ j * eval cs d (x i)) (x i ^ j * e i))) ⟩
    sum (λ i → weight ι i * (x i ^ j * eval cs d (x i)) + weight ι i * (x i ^ j * e i))
      ≈⟨ ∑-distrib-+ {ℕ.suc m} (λ i → weight ι i * (x i ^ j * eval cs d (x i))) (λ i → weight ι i * (x i ^ j * e i)) ⟩
    syndrome x ι j (λ i → eval cs d (x i)) + syndrome x ι j e
      ≈⟨ trans (+-congʳ (syndrome-zero cs d j lt)) (+-identityˡ _) ⟩
    syndrome x ι j e ∎
