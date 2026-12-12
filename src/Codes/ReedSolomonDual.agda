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

------------------------------------------------------------------------
-- The key equation. Let Λ(y) = Σ_{l ≤ t} λ_l·yˡ be an error locator:
-- eᵢ·Λ(xᵢ) = 0 for every i (Λ vanishes wherever the error is nonzero).
-- Then the syndromes Sⱼ = Σᵢ wᵢxᵢʲeᵢ satisfy the linear recurrence
--   Σ_{l ≤ t} λ_l·S_{j+l} = 0   for every j                       (`key-equation`),
-- which Peterson's and the Berlekamp–Massey decoders solve for λ.
-- Proof: exchange the sums; the inner sum is eᵢ·Λ(xᵢ). The weights wᵢ
-- play no role here, so any weights work.
-- Reference: Roth, Introduction to Coding Theory (2006), §6.3 (key
-- equation); E. R. Berlekamp, Algebraic Coding Theory (1968), Ch. 7.

key-equation : ∀ {n} (x : Fin n → Carrier) ι (e : Fin n → Carrier) (λs : ℕ → Carrier) t →
  (∀ i → e i * eval λs t (x i) ≈ 0#) →
  ∀ j → sum {ℕ.suc t} (λ l → λs (toℕ l) * syndrome x ι (j ℕ.+ toℕ l) e) ≈ 0#
key-equation {n} x ι e λs t locates j = begin
  sum {ℕ.suc t} (λ l → λs (toℕ l) * sum (λ i → weight ι i * (x i ^ (j ℕ.+ toℕ l) * e i)))
    ≈⟨ sum-cong-≋ {ℕ.suc t} (λ l → *-distribˡ-sum {n} (λs (toℕ l)) (λ i → weight ι i * (x i ^ (j ℕ.+ toℕ l) * e i))) ⟩
  sum {ℕ.suc t} (λ l → sum (λ i → λs (toℕ l) * (weight ι i * (x i ^ (j ℕ.+ toℕ l) * e i))))
    ≈⟨ ∑-comm {ℕ.suc t} {n} (λ l i → λs (toℕ l) * (weight ι i * (x i ^ (j ℕ.+ toℕ l) * e i))) ⟩
  sum (λ i → sum {ℕ.suc t} (λ l → λs (toℕ l) * (weight ι i * (x i ^ (j ℕ.+ toℕ l) * e i))))
    ≈⟨ sum-cong-≋ {n} (λ i → trans (sum-cong-≋ {ℕ.suc t} (λ l → term i l)) (sym (*-distribˡ-sum {ℕ.suc t} (weight ι i * x i ^ j) (λ l → e i * (λs (toℕ l) * x i ^ toℕ l))))) ⟩
  sum (λ i → (weight ι i * x i ^ j) * sum {ℕ.suc t} (λ l → e i * (λs (toℕ l) * x i ^ toℕ l)))
    ≈⟨ sum-cong-≋ {n} (λ i → *-congˡ (trans (sym (*-distribˡ-sum {ℕ.suc t} (e i) (λ l → λs (toℕ l) * x i ^ toℕ l))) (locates i))) ⟩
  sum (λ i → (weight ι i * x i ^ j) * 0#)
    ≈⟨ sum-zero {n} (λ i → (weight ι i * x i ^ j) * 0#) (λ i → zeroʳ _) ⟩
  0# ∎
  where
  term : ∀ i l → λs (toℕ l) * (weight ι i * (x i ^ (j ℕ.+ toℕ l) * e i)) ≈ (weight ι i * x i ^ j) * (e i * (λs (toℕ l) * x i ^ toℕ l))
  term i l = trans (*-congˡ (*-congˡ (*-congʳ (^-homo-* (x i) j (toℕ l)))))
    (solve 5 (λ c w a b f → c :* (w :* ((a :* b) :* f)) := (w :* a) :* (f :* (c :* b))) refl (λs (toℕ l)) (weight ι i) (x i ^ j) (x i ^ toℕ l) (e i))
