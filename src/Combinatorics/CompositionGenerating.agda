{-# OPTIONS --safe --without-K #-}
-- Bounded compositions as coefficients of a power.
--
-- The block of one digit (Fin w, weight toℕ, value 1) has weight profile
-- 1 + z + … + z^{w−1}. The tuple sums of n such blocks are the layer
-- sizes: C(w, n, s) = `tuples` (n digits) s (`layers`), so by
-- `Combinatorics.WeightedBlocks.convolution`,
--   C(w, n, s) = [z^s] (1 + z + … + z^{w−1})ⁿ.
-- Source: ePrint 2023/850, Section 3.1; ePrint 2025/1332, Section 2.1.
module Combinatorics.CompositionGenerating where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤ᵇ_; _≡ᵇ_; _∸_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (List; []; _∷_; replicate)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Combinatorics.BoundedComposition using (C; Guard)
open import Combinatorics.WeightedBlocks ℕP.+-*-commutativeSemiring using (Block; tuples; [_])
open import Counting.Blocks using (total)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum)

digit : ℕ → Block
digit w = record { size = w ; wt = toℕ ; val = λ _ → 1 }

private
  guard : ∀ {p} {P : Set p} (d : Dec P) k → Guard d k ≡ [ does d ] * k
  guard (yes _) k = sym (ℕP.*-identityˡ k)
  guard (no _) k = refl

  total-sum : ∀ {w} (f : Fin w → ℕ) → total f ≡ sum f
  total-sum {zero} f = refl
  total-sum {suc w} f = cong (f zero +_) (total-sum (λ i → f (suc i)))


layers : ∀ w n s → C w n s ≡ tuples (replicate n (digit w)) s
layers w zero s = trans (guard (s ℕP.≟ 0) 1) (ℕP.*-identityʳ _)
layers w (suc n) s = trans (total-sum {w} (λ j → Guard (toℕ j ℕP.≤? s) (C w n (s ∸ toℕ j))))
  (sum-ext {λ j → Guard (toℕ j ℕP.≤? s) (C w n (s ∸ toℕ j))} {λ x → [ toℕ x ≤ᵇ s ] * (1 * tuples (replicate n (digit w)) (s ∸ toℕ x))} (λ j → trans (guard (toℕ j ℕP.≤? s) _) (cong ([ toℕ j ≤ᵇ s ] *_) (trans (layers w n (s ∸ toℕ j)) (sym (ℕP.*-identityˡ _))))))
  where
  open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum-cong-≋)
  sum-ext : ∀ {f g : Fin w → ℕ} → (∀ i → f i ≡ g i) → sum f ≡ sum g
  sum-ext {f} {g} e = sum-cong-≋ {w} {f} {g} e

-- Hence C(w, n+1, s) = Σ_{k ≤ s} [k < w]·C(w, n, s − k).
open import Combinatorics.WeightedBlocks ℕP.+-*-commutativeSemiring using (conv; profile; convolution)

power : ∀ w n s → C w (suc n) s ≡ conv (profile (digit w)) (tuples (replicate n (digit w))) s
power w n s = trans (layers w (suc n) s) (convolution (digit w) (replicate n (digit w)) s)
