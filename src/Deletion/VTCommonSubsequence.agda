{-# OPTIONS --safe --without-K #-}
-- Varshamov–Tenengolts codes have no long common subsequences.
--
-- A subsequence of x one letter shorter is a single deletion del d x
-- (`one-deletion`). Since VT decoding recovers x from every single
-- deletion, two codewords of VT_a(N) with a common subsequence of length
-- N − 1 are equal (`vt-unique`). Hence distinct codewords x, y of
-- VT_a(N) satisfy L(x, y) < N − 1 (`vt-lcs`) and their indel distance is
-- at least 4 (`vt-indel`), by d(x, y) + 2 L(x, y) = 2N.
-- These are Levenshtein's characterization of single-deletion-correcting
-- codes, applied to the decoder of `Deletion.VarshamovTenengolts`.
-- Reference: V. I. Levenshtein, "Binary codes capable of correcting
-- deletions, insertions, and reversals", Soviet Physics Doklady 10 (1966),
-- 707–710; N. J. A. Sloane, "On single-deletion-correcting codes" (2002),
-- arXiv:math/0207197, §2.
module Deletion.VTCommonSubsequence where

open import Data.Bool.Base using (Bool)
open import Data.Bool.Properties using (_≟_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length; take)
open import Data.List.Properties using (length-take)
open import Data.List.Relation.Binary.Sublist.Propositional using (_⊆_; []; _∷ʳ_; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base
open import Data.Nat.Properties hiding (_≟_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Deletion.VarshamovTenengolts using (Word; del; VT; decode; decode-correct)
open import Words.IndelDistance _≟_ using (lcs; indel; indel-lcs; witness)

private
  length-mono : ∀ {z x : List Bool} → z ⊆ x → length z ≤ length x
  length-mono [] = z≤n
  length-mono (_ ∷ʳ p) = m≤n⇒m≤1+n (length-mono p)
  length-mono (_ ∷ p) = s≤s (length-mono p)

  equal-length : ∀ {z x : List Bool} → z ⊆ x → length z ≡ length x → z ≡ x
  equal-length [] _ = refl
  equal-length (_ ∷ʳ p) e = ⊥-elim (<⇒≱ (s≤s (length-mono p)) (≤-reflexive (sym e)))
  equal-length (refl ∷ p) e = cong (_ ∷_) (equal-length p (suc-injective e))

  take⊆ : ∀ n (w : List Bool) → take n w ⊆ w
  take⊆ zero [] = []
  take⊆ zero (x ∷ w) = x ∷ʳ take⊆ zero w
  take⊆ (suc n) [] = []
  take⊆ (suc n) (x ∷ w) = refl ∷ take⊆ n w

  ⊆-trans : ∀ {u v w : List Bool} → u ⊆ v → v ⊆ w → u ⊆ w
  ⊆-trans p (y ∷ʳ q) = y ∷ʳ ⊆-trans p q
  ⊆-trans (_ ∷ʳ p) (refl ∷ q) = _ ∷ʳ ⊆-trans p q
  ⊆-trans (refl ∷ p) (refl ∷ q) = refl ∷ ⊆-trans p q
  ⊆-trans [] [] = []

one-deletion : ∀ {z x : List Bool} → z ⊆ x → length x ≡ suc (length z) → ∃ λ d → d < length x × z ≡ del d x
one-deletion (y ∷ʳ p) e = 0 , s≤s z≤n , equal-length p (sym (suc-injective e))
one-deletion (refl ∷ p) e with one-deletion p (suc-injective e)
... | d , d< , z≡ = suc d , s≤s d< , cong (_ ∷_) z≡

vt-unique : ∀ {n a x y} {z : List Bool} → VT (suc n) a x → VT (suc n) a y →
  z ⊆ x → z ⊆ y → length z ≡ n → x ≡ y
vt-unique {n} {a} {x} {y} {z} vx@(lx , _) vy@(ly , _) zx zy lz
  with one-deletion zx (trans lx (cong suc (sym lz))) | one-deletion zy (trans ly (cong suc (sym lz)))
... | d , d< , z≡x | d′ , d′< , z≡y = just-injective (begin
  just x              ≡⟨ sym (decode-correct (suc n) a x d vx d<) ⟩
  decode a (del d x)  ≡⟨ cong (decode a) (trans (sym z≡x) z≡y) ⟩
  decode a (del d′ y) ≡⟨ decode-correct (suc n) a y d′ vy d′< ⟩
  just y  ∎)
  where
  open ≡-Reasoning
  just-injective : ∀ {p q : Word} → just p ≡ just q → p ≡ q
  just-injective refl = refl

vt-lcs : ∀ {n a x y} → VT (suc n) a x → VT (suc n) a y → ¬ x ≡ y → lcs x y < n
vt-lcs {n} {a} {x} {y} vx vy x≢y with witness x y
... | w , wx , wy , lw = ≰⇒> λ n≤ → x≢y (vt-unique {n} {a} vx vy (⊆-trans (take⊆ n w) wx) (⊆-trans (take⊆ n w) wy)
        (trans (length-take n w) (m≤n⇒m⊓n≡m (subst (n ≤_) (sym lw) n≤))))

vt-indel : ∀ {n a x y} → VT (suc n) a x → VT (suc n) a y → ¬ x ≡ y → 4 ≤ indel x y
vt-indel {zero} {a} vx vy x≢y = ⊥-elim (n≮0 (vt-lcs {0} {a} vx vy x≢y))
vt-indel {suc n} {a} {x} {y} vx@(lx , _) vy@(ly , _) x≢y = +-cancelʳ-≤ (2 * lcs x y) 4 (indel x y) (begin
  4 + 2 * lcs x y           ≤⟨ +-monoʳ-≤ 4 (*-monoʳ-≤ 2 (≤-pred (vt-lcs {suc n} {a} vx vy x≢y))) ⟩
  4 + 2 * n                 ≡⟨ arith n ⟩
  suc (suc n) + suc (suc n) ≡⟨ sym (cong₂ _+_ lx ly) ⟩
  length x + length y       ≡⟨ sym (indel-lcs x y) ⟩
  indel x y + 2 * lcs x y  ∎)
  where
  open ≤-Reasoning
  arith : ∀ n → 4 + 2 * n ≡ suc (suc n) + suc (suc n)
  arith = solve-∀
