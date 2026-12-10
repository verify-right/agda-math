{-# OPTIONS --safe --without-K #-}
-- Kernel sizes of multiplication by pᵉ on ℤ/pᵏ.
--
-- Count the x < N with a decidable property (`count`). Among
-- 0 ≤ x < n·m (m ≥ 1) exactly n are multiples of m (`multiples`), one in
-- each block [jm, jm + m). Since pᵏ = pᵉ·p^(k−e) for e ≤ k, pᵏ divides
-- pᵉ·x exactly when p^(k−e) divides x, so the kernel of x ↦ pᵉx on ℤ/pᵏ
-- has p^min(e,k) elements (`kernel-count`); for e ≥ k every x lies in it.
-- Any base p ≥ 1 works; primality is not used. A count over the box
-- {0, …, N − 1}ᵐ of a coordinatewise test is the product of the counts
-- (`box-product`), so diag(p^e₁, …, p^eₘ) has ∏ᵢ p^min(eᵢ,k) kernel
-- elements on (ℤ/pᵏ)ᵐ (`diagonal-kernel`).
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Algebra/SharpMinors.lean,
--   `New.Selmer.isLeast_length_matrixKernel` (special case: a diagonal
--   matrix diag(p^eᵢ) with a = pᵏ, whose kernel on (ℤ/pᵏ)ᵐ has length
--   Σᵢ min(eᵢ, k); here the kernel is counted instead of measured by length).
module NumberTheory.KernelCount where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Base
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
-- Counting on boxes {0, …, N − 1}ᵐ

-- Σ_{a<N} f a.
total : ℕ → (ℕ → ℕ) → ℕ
total zero f = 0
total (suc N) f = total N f + f N

total-cong : ∀ N {f g : ℕ → ℕ} → (∀ a → f a ≡ g a) → total N f ≡ total N g
total-cong zero h = refl
total-cong (suc N) h = cong₂ _+_ (total-cong N h) (h N)

-- #{x ∈ {0, …, N − 1}ᵐ : P x}.
countBox : ∀ {m} → ℕ → (Vec ℕ m → Bool) → ℕ
countBox {zero} N P = if P [] then 1 else 0
countBox {suc m} N P = total N (λ a → countBox N (λ x → P (a ∷ x)))

-- The conjunction of one test per coordinate.
allOf : ∀ {m} → Vec (ℕ → Bool) m → Vec ℕ m → Bool
allOf [] [] = true
allOf (A ∷ As) (a ∷ x) = A a ∧ allOf As x

product : ∀ {m} → Vec ℕ m → ℕ
product [] = 1
product (n ∷ ns) = n * product ns

private
  total-zero : ∀ N → total N (λ _ → 0) ≡ 0
  total-zero zero = refl
  total-zero (suc N) = cong (_+ 0) (total-zero N)

  countBox-false : ∀ {m} N → countBox {m} N (λ _ → false) ≡ 0
  countBox-false {zero} N = refl
  countBox-false {suc m} N = trans (total-cong N (λ _ → countBox-false {m} N)) (total-zero N)

  -- Σ_{a<N} [A a]·c = #{a < N : A a}·c.
  total-select : ∀ N A c → total N (λ a → if A a then c else 0) ≡ count N A * c
  total-select zero A c = refl
  total-select (suc N) A c with A N
  ... | true = begin
    total N (λ a → if A a then c else 0) + c ≡⟨ cong (_+ c) (total-select N A c) ⟩
    count N A * c + c                         ≡⟨ cong (count N A * c +_) (sym (+-identityʳ c)) ⟩
    count N A * c + 1 * c                     ≡⟨ sym (*-distribʳ-+ c (count N A) 1) ⟩
    (count N A + 1) * c ∎
    where open ≡-Reasoning
  ... | false = trans (+-identityʳ _) (trans (total-select N A c) (cong (_* c) (sym (+-identityʳ (count N A)))))

  select : ∀ {m} N (b : Bool) (Q : Vec ℕ m → Bool) → countBox N (λ x → b ∧ Q x) ≡ (if b then countBox N Q else 0)
  select N true Q = refl
  select {m} N false Q = countBox-false {m} N

-- A box count of a coordinatewise test is the product of the counts.
box-product : ∀ {m} N (As : Vec (ℕ → Bool) m) → countBox N (allOf As) ≡ product (Data.Vec.Base.map (count N) As)
box-product N [] = refl
box-product N (A ∷ As) = begin
  total N (λ a → countBox N (λ x → A a ∧ allOf As x))
    ≡⟨ total-cong N (λ a → select N (A a) (allOf As)) ⟩
  total N (λ a → if A a then countBox N (allOf As) else 0)
    ≡⟨ total-select N A _ ⟩
  count N A * countBox N (allOf As)
    ≡⟨ cong (count N A *_) (box-product N As) ⟩
  count N A * product (Data.Vec.Base.map (count N) As) ∎
  where open ≡-Reasoning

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

  -- Kernel of diag(p^e₁, …, p^eₘ) on (ℤ/pᵏ)ᵐ: ∏ᵢ p^min(eᵢ,k) elements.
  diagonal-kernel : ∀ {m} (es : Vec ℕ m) k →
    countBox (p ^ k) (allOf (Data.Vec.Base.map (λ e x → does (p ^ k ∣? p ^ e * x)) es))
      ≡ product (Data.Vec.Base.map (λ e → p ^ (e ⊓ k)) es)
  diagonal-kernel es k = trans (box-product (p ^ k) (Data.Vec.Base.map (λ e x → does (p ^ k ∣? p ^ e * x)) es)) (cong product (map-kernels es))
    where
    map-kernels : ∀ {m} (es : Vec ℕ m) →
      Data.Vec.Base.map (count (p ^ k)) (Data.Vec.Base.map (λ e x → does (p ^ k ∣? p ^ e * x)) es)
        ≡ Data.Vec.Base.map (λ e → p ^ (e ⊓ k)) es
    map-kernels [] = refl
    map-kernels (e ∷ es) = cong₂ _∷_ (kernel-count e k) (map-kernels es)
