{-# OPTIONS --safe --without-K #-}
-- The binary-reflected Gray code on fixed-width bit vectors.
--
-- Bits are stored least significant first. The Gray code of x has bit
-- gᵢ = xᵢ ⊕ xᵢ₊₁ (with x_w = 0), and the decoder takes suffix XORs
-- xᵢ = gᵢ ⊕ gᵢ₊₁ ⊕ ⋯. Results:
--   * `ungray-gray`, `gray-ungray`: the two maps are inverse;
--   * `gray-⊕`: the Gray code is linear over 𝔽₂;
--   * `gray-inc`: consecutive integers (mod 2ʷ, including the wraparound
--     2ʷ − 1 ↦ 0) have Gray codes at Hamming distance 1, for w > 0;
--   * `weight-⊕`: |x ⊕ y| + 2|x ∧ y| = |x| + |y| (popcount identity).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/Data/BitVec/GrayPopcountWalsh.lean,
--   namespace PaperLib.Data.BitVec.GrayPopcountWalsh: `toGrayCode`,
--   `ofGrayCode`, `ofGrayCode_toGrayCode`, `toGrayCode_ofGrayCode`,
--   `hammingDist_toGray_succ_eq_one`, `popcount_xor_parity_identity`
--   (Vec Bool instead of BitVec; increment is the carry recursion rather
--   than addition of BitVec).
-- Reference: F. Gray, "Pulse code communication", US Patent 2,632,058 (1953);
-- D. E. Knuth, TAOCP Vol. 4A, §7.2.1.1, equations (7)–(8).
module Bits.GrayCode where

open import Data.Bool.Base using (Bool; true; false; not; _xor_; _∧_)
open import Data.Bool.Properties using (xor-assoc; xor-same; xor-identityʳ)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (+-suc; +-assoc; +-comm)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; replicate)
open import Relation.Binary.PropositionalEquality

Bits : ℕ → Set
Bits = Vec Bool

-- Lowest bit, 0 for the empty vector.
low : ∀ {n} → Bits n → Bool
low [] = false
low (b ∷ _) = b

gray : ∀ {n} → Bits n → Bits n
gray [] = []
gray (x ∷ xs) = (x xor low xs) ∷ gray xs

ungray : ∀ {n} → Bits n → Bits n
ungray [] = []
ungray (g ∷ gs) = (g xor low (ungray gs)) ∷ ungray gs

private
  cancel : ∀ a b → (a xor b) xor b ≡ a
  cancel a b = trans (xor-assoc a b b) (trans (cong (a xor_) (xor-same b)) (xor-identityʳ a))

ungray-gray : ∀ {n} (x : Bits n) → ungray (gray x) ≡ x
ungray-gray [] = refl
ungray-gray (x ∷ xs) rewrite ungray-gray xs = cong (_∷ xs) (cancel x (low xs))

gray-ungray : ∀ {n} (g : Bits n) → gray (ungray g) ≡ g
gray-ungray [] = refl
gray-ungray (g ∷ gs) rewrite gray-ungray gs = cong (_∷ gs) (cancel g (low (ungray gs)))

------------------------------------------------------------------------
-- Linearity

_⊕_ : ∀ {n} → Bits n → Bits n → Bits n
_⊕_ = zipWith _xor_

private
  swap4 : ∀ a b c d → (a xor b) xor (c xor d) ≡ (a xor c) xor (b xor d)
  swap4 false false false false = refl
  swap4 false false false true = refl
  swap4 false false true false = refl
  swap4 false false true true = refl
  swap4 false true false false = refl
  swap4 false true false true = refl
  swap4 false true true false = refl
  swap4 false true true true = refl
  swap4 true false false false = refl
  swap4 true false false true = refl
  swap4 true false true false = refl
  swap4 true false true true = refl
  swap4 true true false false = refl
  swap4 true true false true = refl
  swap4 true true true false = refl
  swap4 true true true true = refl

low-⊕ : ∀ {n} (x y : Bits n) → low (x ⊕ y) ≡ low x xor low y
low-⊕ [] [] = refl
low-⊕ (_ ∷ _) (_ ∷ _) = refl

gray-⊕ : ∀ {n} (x y : Bits n) → gray (x ⊕ y) ≡ gray x ⊕ gray y
gray-⊕ [] [] = refl
gray-⊕ (x ∷ xs) (y ∷ ys) rewrite low-⊕ xs ys | gray-⊕ xs ys =
  cong (_∷ gray xs ⊕ gray ys) (swap4 x y (low xs) (low ys))

------------------------------------------------------------------------
-- Successor and Hamming distance

-- x + 1 mod 2ⁿ.
inc : ∀ {n} → Bits n → Bits n
inc [] = []
inc (false ∷ xs) = true ∷ xs
inc (true ∷ xs) = false ∷ inc xs

weight : ∀ {n} → Bits n → ℕ
weight [] = 0
weight (true ∷ xs) = suc (weight xs)
weight (false ∷ xs) = weight xs

dist : ∀ {n} → Bits n → Bits n → ℕ
dist x y = weight (x ⊕ y)

private
  dist-self : ∀ {n} (x : Bits n) → dist x x ≡ 0
  dist-self [] = refl
  dist-self (x ∷ xs) rewrite xor-same x = dist-self xs

  flip-first : ∀ {n} b (xs : Bits n) → dist (b ∷ xs) (not b ∷ xs) ≡ 1
  flip-first false xs rewrite dist-self xs = refl
  flip-first true xs rewrite dist-self xs = refl

  low-inc : ∀ {n} (xs : Bits (suc n)) → low (inc xs) ≡ not (low xs)
  low-inc (false ∷ _) = refl
  low-inc (true ∷ _) = refl

  xor-not : ∀ a b → a xor not b ≡ not (a xor b)
  xor-not false b = refl
  xor-not true b = refl

gray-inc : ∀ {n} (x : Bits (suc n)) → dist (gray x) (gray (inc x)) ≡ 1
gray-inc (false ∷ xs) = flip-first (low xs) (gray xs)
gray-inc (true ∷ []) = refl
gray-inc (true ∷ y ∷ ys) rewrite low-inc (y ∷ ys) | xor-same (not y) = gray-inc (y ∷ ys)

------------------------------------------------------------------------
-- Popcount identity

weight-⊕ : ∀ {n} (x y : Bits n) →
  weight (x ⊕ y) + 2 * weight (zipWith _∧_ x y) ≡ weight x + weight y
weight-⊕ [] [] = refl
weight-⊕ (false ∷ xs) (false ∷ ys) = weight-⊕ xs ys
weight-⊕ (false ∷ xs) (true ∷ ys) = trans (cong suc (weight-⊕ xs ys)) (sym (+-suc (weight xs) (weight ys)))
weight-⊕ (true ∷ xs) (false ∷ ys) = cong suc (weight-⊕ xs ys)
weight-⊕ (true ∷ xs) (true ∷ ys) = begin
  weight (xs ⊕ ys) + 2 * suc a       ≡⟨ cong (weight (xs ⊕ ys) +_) (arith a) ⟩
  weight (xs ⊕ ys) + (2 + 2 * a)     ≡⟨ +-comm (weight (xs ⊕ ys)) (2 + 2 * a) ⟩
  2 + (2 * a + weight (xs ⊕ ys))     ≡⟨ cong (λ t → 2 + t) (+-comm (2 * a) _) ⟩
  2 + (weight (xs ⊕ ys) + 2 * a)     ≡⟨ cong (λ t → 2 + t) (weight-⊕ xs ys) ⟩
  suc (suc (weight xs + weight ys))  ≡⟨ cong suc (sym (+-suc (weight xs) (weight ys))) ⟩
  suc (weight xs + suc (weight ys))  ∎
  where
  open ≡-Reasoning
  a = weight (zipWith _∧_ xs ys)
  arith : ∀ a → 2 * suc a ≡ 2 + 2 * a
  arith a = cong suc (+-suc a (a + 0))
