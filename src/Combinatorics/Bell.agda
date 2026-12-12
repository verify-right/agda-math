{-# OPTIONS --safe --without-K #-}
-- Bell numbers and their binomial recurrence.
--
-- With S(n, k) the Stirling numbers of the second kind
-- (`Combinatorics.Stirling.S`),
--   S(n+1, k+1) = Σ_{j ≤ n} C(n, j)·S(j, k)                      (`binomial-S`):
-- both sides obey S's recurrence and agree on the boundary. The right side
-- P(n, k) satisfies P(n+1, k+1) = P(n, k) + (k+2)·P(n, k+1) by Pascal's rule
-- and S's recurrence. (Combinatorially: choose the j elements not in the
-- block of n + 1.) Summing over k, the Bell numbers B(n) = Σ_k S(n, k)
-- satisfy
--   B(n+1) = Σ_{j ≤ n} C(n, j)·B(j)                               (`bell`).
-- Reference: Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., §1.9;
-- OEIS A000110.
module Combinatorics.Bell where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; s≤s; z≤n)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
open import Probability.FixedWeight using (choose; choose-above)
import Data.Integer.Properties as ZP
open import Combinatorics.Stirling ZP.+-*-commutativeRing using (S)
open ≡-Reasoning

-- Σ_{j ≤ m} f j.
Σ≤ : ℕ → (ℕ → ℕ) → ℕ
Σ≤ zero f = f 0
Σ≤ (suc m) f = Σ≤ m f + f (suc m)

private
  Σ-cong : ∀ m {f g : ℕ → ℕ} → (∀ j → f j ≡ g j) → Σ≤ m f ≡ Σ≤ m g
  Σ-cong zero e = e 0
  Σ-cong (suc m) e = cong₂ _+_ (Σ-cong m e) (e (suc m))

  Σ-+ : ∀ m (f g : ℕ → ℕ) → Σ≤ m (λ j → f j + g j) ≡ Σ≤ m f + Σ≤ m g
  Σ-+ zero f g = refl
  Σ-+ (suc m) f g = trans (cong (_+ (f (suc m) + g (suc m))) (Σ-+ m f g)) (shuffle (Σ≤ m f) (Σ≤ m g) _ _)
    where
    shuffle : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
    shuffle = solve-∀

  Σ-* : ∀ m a (f : ℕ → ℕ) → Σ≤ m (λ j → a * f j) ≡ a * Σ≤ m f
  Σ-* zero a f = refl
  Σ-* (suc m) a f = trans (cong (_+ a * f (suc m)) (Σ-* m a f)) (sym (NP.*-distribˡ-+ a (Σ≤ m f) _))

  Σ-shift : ∀ m (f : ℕ → ℕ) → Σ≤ (suc m) f ≡ f 0 + Σ≤ m (λ j → f (suc j))
  Σ-shift zero f = refl
  Σ-shift (suc m) f = trans (cong (_+ f (suc (suc m))) (Σ-shift m f)) (NP.+-assoc (f 0) _ _)

  Σ-zero : ∀ m → Σ≤ m (λ _ → 0) ≡ 0
  Σ-zero zero = refl
  Σ-zero (suc m) = cong (_+ 0) (Σ-zero m)

  -- Σ_{j ≤ m} Σ_{k ≤ m'} f j k = Σ_{k ≤ m'} Σ_{j ≤ m} f j k.
  Σ-swap : ∀ m m' (f : ℕ → ℕ → ℕ) → Σ≤ m (λ j → Σ≤ m' (f j)) ≡ Σ≤ m' (λ k → Σ≤ m (λ j → f j k))
  Σ-swap zero m' f = refl
  Σ-swap (suc m) m' f = trans (cong (_+ Σ≤ m' (f (suc m))) (Σ-swap m m' f)) (sym (Σ-+ m' _ _))

  S-vanish : ∀ n k → n < k → S n k ≡ 0
  S-vanish zero (suc k) _ = refl
  S-vanish (suc n) (suc k) (s≤s n<k) = cong₂ _+_ (S-vanish n k n<k)
    (trans (cong (suc k *_) (S-vanish n (suc k) (NP.m<n⇒m<1+n n<k))) (NP.*-zeroʳ (suc k)))

  S-one : ∀ n → S (suc n) 1 ≡ 1
  S-one zero = refl
  S-one (suc n) = trans (cong (λ t → t + 0) (S-one n)) refl

-- P(n, k) = Σ_{j ≤ n} C(n, j)·S(j, k).
P : ℕ → ℕ → ℕ
P n k = Σ≤ n (λ j → choose n j * S j k)

private
  P-zero : ∀ n → P (suc n) 0 ≡ 1
  P-zero n = trans (Σ-shift n _) (cong (1 +_) (trans (Σ-cong n (λ j → NP.*-zeroʳ (choose (suc n) (suc j)))) (Σ-zero n)))

  P-step : ∀ n k → P (suc n) (suc k) ≡ P n k + suc (suc k) * P n (suc k)
  P-step n k = begin
    Σ≤ (suc n) (λ j → choose (suc n) j * S j (suc k))
      ≡⟨ Σ-shift n _ ⟩
    0 + Σ≤ n (λ j → (choose n j + choose n (suc j)) * S (suc j) (suc k))
      ≡⟨ trans (Σ-cong n (λ j → NP.*-distribʳ-+ (S (suc j) (suc k)) (choose n j) _)) (Σ-+ n _ _) ⟩
    Σ≤ n (λ j → choose n j * S (suc j) (suc k)) + Σ≤ n (λ j → choose n (suc j) * S (suc j) (suc k))
      ≡⟨ cong₂ _+_ first second ⟩
    (P n k + suc k * P n (suc k)) + P n (suc k)
      ≡⟨ arrange (P n k) k (P n (suc k)) ⟩
    P n k + suc (suc k) * P n (suc k) ∎
    where
    arrange : ∀ a k b → (a + suc k * b) + b ≡ a + suc (suc k) * b
    arrange = solve-∀
    first : Σ≤ n (λ j → choose n j * S (suc j) (suc k)) ≡ P n k + suc k * P n (suc k)
    first = trans (Σ-cong n (λ j → split (choose n j) (S j k) (S j (suc k)) k))
      (trans (Σ-+ n _ _) (cong (P n k +_) (Σ-* n (suc k) _)))
      where
      split : ∀ c a b k → c * (a + suc k * b) ≡ c * a + suc k * (c * b)
      split = solve-∀
    -- Σ_{j<n} C(n, j+1)·S(j+1, k+1) = P(n, k+1): j = 0 and j = n + 1 terms vanish.
    second : Σ≤ n (λ j → choose n (suc j) * S (suc j) (suc k)) ≡ P n (suc k)
    second = sym (begin
      P n (suc k)
        ≡⟨ sym (NP.+-identityʳ _) ⟩
      P n (suc k) + 0
        ≡⟨ cong (P n (suc k) +_) (sym (cong (_* S (suc n) (suc k)) (choose-above n (suc n) (NP.n<1+n n)))) ⟩
      Σ≤ (suc n) (λ j → choose n j * S j (suc k))
        ≡⟨ Σ-shift n _ ⟩
      Σ≤ n (λ j → choose n (suc j) * S (suc j) (suc k)) ∎)

binomial-S : ∀ n k → P n k ≡ S (suc n) (suc k)
binomial-S zero k = trans (NP.*-identityˡ _) (sym (trans (cong (S 0 k +_) (NP.*-zeroʳ (suc k))) (NP.+-identityʳ _)))
binomial-S (suc n) zero = trans (P-zero n) (sym (S-one (suc n)))
binomial-S (suc n) (suc k) = trans (P-step n k) (cong₂ (λ a b → a + suc (suc k) * b) (binomial-S n k) (binomial-S n (suc k)))

-- Bell numbers: B(n) = Σ_{k ≤ n} S(n, k).
B : ℕ → ℕ
B n = Σ≤ n (S n)

bell : ∀ n → B (suc n) ≡ Σ≤ n (λ j → choose n j * B j)
bell n = begin
  Σ≤ (suc n) (S (suc n))
    ≡⟨ Σ-shift n _ ⟩
  0 + Σ≤ n (λ k → S (suc n) (suc k))
    ≡⟨ Σ-cong n (λ k → sym (binomial-S n k)) ⟩
  Σ≤ n (λ k → Σ≤ n (λ j → choose n j * S j k))
    ≡⟨ sym (Σ-swap n n _) ⟩
  Σ≤ n (λ j → Σ≤ n (λ k → choose n j * S j k))
    ≡⟨ Σ-cong n (λ j → trans (Σ-* n (choose n j) (S j)) (truncate n j)) ⟩
  Σ≤ n (λ j → choose n j * B j) ∎
  where
  -- Σ_{k ≤ n} S(j, k) = B(j) when j ≤ n; when j > n, C(n, j) = 0 anyway.
  truncate : ∀ n j → choose n j * Σ≤ n (S j) ≡ choose n j * B j
  truncate n j with NP.≤-<-connex j n
  ... | inj₂ n<j = trans (cong (_* Σ≤ n (S j)) (choose-above n j n<j)) (sym (cong (_* B j) (choose-above n j n<j)))
  ... | inj₁ j≤n = cong (choose n j *_) (subst (λ m → Σ≤ m (S j) ≡ B j) (NP.m+[n∸m]≡n j≤n) (extend j (n ∸ j)))
    where
    extend : ∀ j d → Σ≤ (j + d) (S j) ≡ B j
    extend j zero = cong (λ m → Σ≤ m (S j)) (NP.+-identityʳ j)
    extend j (suc d) = trans (cong (λ m → Σ≤ m (S j)) (NP.+-suc j d))
      (trans (cong (_+ S j (suc (j + d))) (extend j d)) (trans (cong (B j +_) (S-vanish j (suc (j + d)) (s≤s (NP.m≤m+n j d)))) (NP.+-identityʳ _)))

private
  _ : B 5 ≡ 52
  _ = refl

------------------------------------------------------------------------
-- Touchard (exponential) polynomials T_n(x) = Σ_k S(n, k)·xᵏ, at natural x:
--   T_{n+1}(x) = x·Σ_{j ≤ n} C(n, j)·T_j(x)                        (`touchard`).
-- B(n) = T_n(1). Reference: J. Touchard, Sur les cycles des substitutions,
-- Acta Math. 70 (1939); OEIS A048993.

open import Data.Nat.Base using (_^_)

T : ℕ → ℕ → ℕ
T n x = Σ≤ n (λ k → S n k * x ^ k)

touchard : ∀ n x → T (suc n) x ≡ x * Σ≤ n (λ j → choose n j * T j x)
touchard n x = begin
  Σ≤ (suc n) (λ k → S (suc n) k * x ^ k)
    ≡⟨ Σ-shift n _ ⟩
  0 + Σ≤ n (λ k → S (suc n) (suc k) * x ^ suc k)
    ≡⟨ Σ-cong n (λ k → trans (cong (_* x ^ suc k) (sym (binomial-S n k))) (rearrange k)) ⟩
  Σ≤ n (λ k → x * Σ≤ n (λ j → choose n j * (S j k * x ^ k)))
    ≡⟨ trans (Σ-* n x _) (cong (x *_) (sym (Σ-swap n n _))) ⟩
  x * Σ≤ n (λ j → Σ≤ n (λ k → choose n j * (S j k * x ^ k)))
    ≡⟨ cong (x *_) (Σ-cong n (λ j → trans (Σ-* n (choose n j) _) (cut j))) ⟩
  x * Σ≤ n (λ j → choose n j * T j x) ∎
  where
  rearrange : ∀ k → P n k * x ^ suc k ≡ x * Σ≤ n (λ j → choose n j * (S j k * x ^ k))
  rearrange k = begin
    P n k * (x * x ^ k)
      ≡⟨ shuffle (P n k) x (x ^ k) ⟩
    x * (P n k * x ^ k)
      ≡⟨ cong (x *_) (trans (sym (Σ-*ʳ n (x ^ k) _)) (Σ-cong n (λ j → NP.*-assoc (choose n j) (S j k) (x ^ k)))) ⟩
    x * Σ≤ n (λ j → choose n j * (S j k * x ^ k)) ∎
    where
    shuffle : ∀ p x y → p * (x * y) ≡ x * (p * y)
    shuffle = solve-∀
    Σ-*ʳ : ∀ m a (f : ℕ → ℕ) → Σ≤ m (λ j → f j * a) ≡ Σ≤ m f * a
    Σ-*ʳ zero a f = refl
    Σ-*ʳ (suc m) a f = trans (cong (_+ f (suc m) * a) (Σ-*ʳ m a f)) (sym (NP.*-distribʳ-+ a (Σ≤ m f) _))
  -- As in `bell`: C(n, j)·Σ_{k ≤ n} = C(n, j)·Σ_{k ≤ j}.
  cut : ∀ j → choose n j * Σ≤ n (λ k → S j k * x ^ k) ≡ choose n j * T j x
  cut j with NP.≤-<-connex j n
  ... | inj₂ n<j = trans (cong (_* Σ≤ n (λ k → S j k * x ^ k)) (choose-above n j n<j)) (sym (cong (_* T j x) (choose-above n j n<j)))
  ... | inj₁ j≤n = cong (choose n j *_) (subst (λ m → Σ≤ m (λ k → S j k * x ^ k) ≡ T j x) (NP.m+[n∸m]≡n j≤n) (extend (n ∸ j)))
    where
    extend : ∀ d → Σ≤ (j + d) (λ k → S j k * x ^ k) ≡ T j x
    extend zero = cong (λ m → Σ≤ m (λ k → S j k * x ^ k)) (NP.+-identityʳ j)
    extend (suc d) = trans (cong (λ m → Σ≤ m (λ k → S j k * x ^ k)) (NP.+-suc j d))
      (trans (cong (_+ S j (suc (j + d)) * x ^ suc (j + d)) (extend d))
        (trans (cong (λ t → T j x + t * x ^ suc (j + d)) (S-vanish j (suc (j + d)) (s≤s (NP.m≤m+n j d)))) (NP.+-identityʳ _)))

private
  -- T₃(2) = 2 + 3·4 + 8 = 22.
  _ : T 3 2 ≡ 22
  _ = refl
