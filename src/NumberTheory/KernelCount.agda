{-# OPTIONS --safe --without-K #-}
-- Kernel sizes of multiplication by pᵉ on ℤ/pᵏ.
--
-- Count the x < N with a decidable property (`count`). Among
-- 0 ≤ x < n·m (m ≥ 1) exactly n are multiples of m (`multiples`), one in
-- each block [jm, jm + m). Since pᵏ = pᵉ·p^(k−e) for e ≤ k, pᵏ divides
-- pᵉ·x exactly when p^(k−e) divides x, so the kernel of x ↦ pᵉx on ℤ/pᵏ
-- has p^min(e,k) elements (`kernel-count`); for e ≥ k every x lies in it.
-- Any base p ≥ 1 works; primality is not used. For a diagonal matrix the
-- kernel is the product of these coordinate kernels.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Algebra/SharpMinors.lean,
--   `New.Selmer.isLeast_length_matrixKernel` (special case: the 1×1 matrix
--   (pᵉ) with a = pᵏ, whose kernel on ℤ/pᵏ has length min(e, k); here the
--   kernel is counted instead of measured by length).
module NumberTheory.KernelCount where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Divisibility using (_∣_; _∣?_; ∣⇒≤; ∣m+n∣m⇒∣n; n∣m*n; ∣-trans; *-monoʳ-∣; *-cancelˡ-∣; ∣-refl; divides)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality

-- #{x < N : P x}.
count : ℕ → (ℕ → Bool) → ℕ
count zero P = 0
count (suc N) P = count N P + (if P N then 1 else 0)

count-cong : ∀ N {P Q : ℕ → Bool} → (∀ x → x < N → P x ≡ Q x) → count N P ≡ count N Q
count-cong zero h = refl
count-cong (suc N) {P} {Q} h = cong₂ (λ a b → a + (if b then 1 else 0)) (count-cong N (λ x x<N → h x (m<n⇒m<1+n x<N))) (h N ≤-refl)

count-split : ∀ a b P → count (a + b) P ≡ count a P + count b (λ r → P (a + r))
count-split a zero P = trans (cong (λ t → count t P) (+-identityʳ a)) (sym (+-identityʳ _))
count-split a (suc b) P = begin
  count (a + suc b) P                                         ≡⟨ cong (λ t → count t P) (+-suc a b) ⟩
  count (a + b) P + (if P (a + b) then 1 else 0)              ≡⟨ cong (_+ (if P (a + b) then 1 else 0)) (count-split a b P) ⟩
  count a P + count b (λ r → P (a + r)) + (if P (a + b) then 1 else 0) ≡⟨ +-assoc (count a P) _ _ ⟩
  count a P + count (suc b) (λ r → P (a + r))                  ∎
  where open ≡-Reasoning

count-all : ∀ N → count N (λ _ → true) ≡ N
count-all zero = refl
count-all (suc N) = trans (cong (_+ 1) (count-all N)) (+-comm N 1)

private
  -- Exactly one r < m (namely 0) is 0.
  count-zero : ∀ m → count (suc m) (λ r → r ≡ᵇ 0) ≡ 1
  count-zero zero = refl
  count-zero (suc m) = trans (+-identityʳ _) (count-zero m)

  decide : ∀ {A B : Set} → (A → B) → (B → A) → (a : Dec A) (b : Dec B) → does a ≡ does b
  decide f g (yes _) (yes _) = refl
  decide f g (yes a) (no ¬b) = ⊥-elim (¬b (f a))
  decide f g (no ¬a) (yes b) = ⊥-elim (¬a (g b))
  decide f g (no _) (no _) = refl

  zero? : ∀ r → Dec (r ≡ 0)
  zero? r = r ≟ 0

  ≡ᵇ-does : ∀ r → (r ≡ᵇ 0) ≡ does (zero? r)
  ≡ᵇ-does zero = refl
  ≡ᵇ-does (suc r) = refl

-- n of the x < n·m are multiples of m.
multiples : ∀ m n → count (n * suc m) (λ x → does (suc m ∣? x)) ≡ n
multiples m zero = refl
multiples m (suc n) = begin
  count (suc m + n * suc m) P                                 ≡⟨ cong (λ t → count t P) (+-comm (suc m) (n * suc m)) ⟩
  count (n * suc m + suc m) P                                 ≡⟨ count-split (n * suc m) (suc m) P ⟩
  count (n * suc m) P + count (suc m) (λ r → P (n * suc m + r)) ≡⟨ cong₂ _+_ (multiples m n) (trans (count-cong (suc m) block) (count-zero m)) ⟩
  n + 1                                                       ≡⟨ +-comm n 1 ⟩
  suc n                                                       ∎
  where
  open ≡-Reasoning
  P = λ x → does (suc m ∣? x)
  block : ∀ r → r < suc m → P (n * suc m + r) ≡ (r ≡ᵇ 0)
  block r r<m = trans (decide (to r r<m) (from r) (suc m ∣? (n * suc m + r)) (zero? r)) (sym (≡ᵇ-does r))
    where
    to : ∀ r → r < suc m → suc m ∣ n * suc m + r → r ≡ 0
    to zero _ _ = refl
    to (suc r′) r<m d = ⊥-elim (<⇒≱ r<m (∣⇒≤ (∣m+n∣m⇒∣n d (n∣m*n n))))
    from : ∀ r → r ≡ 0 → suc m ∣ n * suc m + r
    from r refl = subst (suc m ∣_) (sym (+-identityʳ _)) (n∣m*n n)

------------------------------------------------------------------------
-- Kernels of x ↦ pᵉx on ℤ/pᵏ

module _ (q : ℕ) where
  p : ℕ
  p = suc q

  kernel : ℕ → ℕ → ℕ
  kernel e k = count (p ^ k) (λ x → does (p ^ k ∣? p ^ e * x))

  private
    multiples′ : ∀ m .{{_ : NonZero m}} n → count (n * m) (λ x → does (m ∣? x)) ≡ n
    multiples′ (suc m) n = multiples m n

    split-power : ∀ {e k} → e ≤ k → p ^ k ≡ p ^ e * p ^ (k ∸ e)
    split-power {e} {k} e≤k = trans (cong (p ^_) (sym (m+[n∸m]≡n e≤k))) (^-distribˡ-+-* p e (k ∸ e))

  -- #{x < pᵏ : pᵏ ∣ pᵉx} = p^min(e,k).
  kernel-count : ∀ e k → kernel e k ≡ p ^ (e ⊓ k)
  kernel-count e k with ≤-total e k
  ... | inj₁ e≤k = begin
    count (p ^ k) (λ x → does (p ^ k ∣? p ^ e * x))
      ≡⟨ cong (λ t → count t (λ x → does (p ^ k ∣? p ^ e * x))) (split-power e≤k) ⟩
    count (p ^ e * p ^ d) (λ x → does (p ^ k ∣? p ^ e * x))
      ≡⟨ count-cong (p ^ e * p ^ d) (λ x _ → decide (to x) (from x) (p ^ k ∣? p ^ e * x) (p ^ d ∣? x)) ⟩
    count (p ^ e * p ^ d) (λ x → does (p ^ d ∣? x))
      ≡⟨ multiples′ (p ^ d) {{m^n≢0 p d}} (p ^ e) ⟩
    p ^ e
      ≡⟨ cong (p ^_) (sym (m≤n⇒m⊓n≡m e≤k)) ⟩
    p ^ (e ⊓ k) ∎
    where
    open ≡-Reasoning
    d = k ∸ e
    to : ∀ x → p ^ k ∣ p ^ e * x → p ^ d ∣ x
    to x h = *-cancelˡ-∣ (p ^ e) {{m^n≢0 p e}} (subst (_∣ p ^ e * x) (split-power e≤k) h)
    from : ∀ x → p ^ d ∣ x → p ^ k ∣ p ^ e * x
    from x h = subst (_∣ p ^ e * x) (sym (split-power e≤k)) (*-monoʳ-∣ (p ^ e) h)
  ... | inj₂ k≤e = trans (count-cong (p ^ k) (λ x _ → decide (λ _ → _) (λ _ → always x) (p ^ k ∣? p ^ e * x) (yes tt)))
      (trans (count-all (p ^ k)) (cong (p ^_) (sym (m≥n⇒m⊓n≡n k≤e))))
    where
    open import Data.Unit.Base using (tt)
    always : ∀ x → p ^ k ∣ p ^ e * x
    always x = ∣-trans (subst (p ^ k ∣_) (sym (split-power k≤e)) (m∣m*n (p ^ (e ∸ k)))) (m∣m*n x)
      where open import Data.Nat.Divisibility using (m∣m*n)
