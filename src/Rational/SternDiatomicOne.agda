{-# OPTIONS --safe --without-K #-}
-- fusc n = 1 exactly at the powers of two.
--
-- `Rational.SternDiatomic.fusc-power` gives fusc (2ᵏ) = 1. Conversely,
-- fusc n = 1 ⇒ n = 2ᵏ (`one-power`). Proof by induction on n through
-- n = 2m or 2m + 1: fusc (2m) = fusc m; fusc (2m + 1) = fusc m + fusc (m+1)
-- = 1 forces fusc m = 0, i.e. m = 0, because fusc is positive on n ≥ 1
-- (`positive`).
-- Provenance:
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb), PaperLib/NumberTheory/ContinuedFractions/
--   SternDiatomic/CoprimePairs.lean, `fusc_eq_one_iff` (port).
module Rational.SternDiatomicOne where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; +-suc; m≤m+n; m≤n+m; +-mono-≤; n<1+n; <-trans)
open import Data.Nat.Induction using (<-rec)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality
open import Rational.SternDiatomic using (fusc; fusc-even; fusc-odd)

private
  -- n = 2m or n = 2m + 1.
  halve : ∀ n → Σ ℕ λ m → n ≡ 2 * m ⊎ n ≡ suc (2 * m)
  halve zero = 0 , inj₁ refl
  halve (suc n) = next (halve n)
    where
    next : (Σ ℕ λ m → n ≡ 2 * m ⊎ n ≡ suc (2 * m)) → Σ ℕ λ m → suc n ≡ 2 * m ⊎ suc n ≡ suc (2 * m)
    next (m , inj₁ e) = m , inj₂ (cong suc e)
    next (m , inj₂ e) = suc m , inj₁ (trans (cong suc e) (cong suc (sym (+-suc m (m + 0)))))

  -- 1 + m < 2(1 + m) and 1 + m < 2(1 + m) + 1.
  half< : ∀ m → suc m < 2 * suc m
  half< m = s≤s (subst (suc m ≤_) (sym (+-suc m (m + 0))) (s≤s (m≤m+n m (m + 0))))

  half<′ : ∀ m → suc m < suc (2 * suc m)
  half<′ m = <-trans (half< m) (n<1+n _)

  case : ∀ {n} {P : Set} → n ≡ 2 * 0 → 1 ≤ n → P
  case refl ()

-- fusc n ≥ 1 for n ≥ 1.
positive : ∀ n → 1 ≤ n → 1 ≤ fusc n
positive = <-rec (λ n → 1 ≤ n → 1 ≤ fusc n) step
  where
  step : ∀ n → (∀ {m} → m < n → 1 ≤ m → 1 ≤ fusc m) → 1 ≤ n → 1 ≤ fusc n
  step n rec 1≤n = split (halve n)
    where
    split : (Σ ℕ λ m → n ≡ 2 * m ⊎ n ≡ suc (2 * m)) → 1 ≤ fusc n
    split (zero , inj₁ e) = case e 1≤n
    split (suc m , inj₁ e) = subst (λ x → 1 ≤ fusc x) (sym e)
      (subst (1 ≤_) (sym (fusc-even (suc m))) (rec {suc m} (subst (suc m <_) (sym e) (half< m)) (s≤s z≤n)))
    split (zero , inj₂ e) = subst (λ x → 1 ≤ fusc x) (sym e) (s≤s z≤n)
    split (suc m , inj₂ e) = subst (λ x → 1 ≤ fusc x) (sym e)
      (subst (1 ≤_) (sym (fusc-odd (suc m)))
        (≤-trans (rec {suc m} (subst (suc m <_) (sym e) (half<′ m)) (s≤s z≤n)) (m≤m+n _ _)))

-- fusc n = 1 ⇒ n = 2ᵏ.
one-power : ∀ n → fusc n ≡ 1 → Σ ℕ λ k → n ≡ 2 ^ k
one-power = <-rec (λ n → fusc n ≡ 1 → Σ ℕ λ k → n ≡ 2 ^ k) step
  where
  step : ∀ n → (∀ {m} → m < n → fusc m ≡ 1 → Σ ℕ λ k → m ≡ 2 ^ k) → fusc n ≡ 1 → Σ ℕ λ k → n ≡ 2 ^ k
  step n rec one = split (halve n)
    where
    split : (Σ ℕ λ m → n ≡ 2 * m ⊎ n ≡ suc (2 * m)) → Σ ℕ λ k → n ≡ 2 ^ k
    split (zero , inj₁ e) = ⊥-elim (0≢1 (trans (sym (cong fusc e)) one))
      where
      0≢1 : 0 ≡ 1 → ⊥
      0≢1 ()
    split (suc m , inj₁ e) = lift (rec {suc m} (subst (suc m <_) (sym e) (half< m))
      (trans (sym (fusc-even (suc m))) (trans (cong fusc (sym e)) one)))
      where
      lift : (Σ ℕ λ k → suc m ≡ 2 ^ k) → Σ ℕ λ k → n ≡ 2 ^ k
      lift (k , ek) = suc k , trans e (cong (2 *_) ek)
    split (zero , inj₂ e) = 0 , e
    split (suc m , inj₂ e) = ⊥-elim (too-big (≤-trans (+-mono-≤ (positive (suc m) (s≤s z≤n)) (positive (suc (suc m)) (s≤s z≤n)))
      (Data.Nat.Properties.≤-reflexive (trans (sym (fusc-odd (suc m))) (trans (cong fusc (sym e)) one)))))
      where
      import Data.Nat.Properties
      too-big : 2 ≤ 1 → ⊥
      too-big (s≤s ())

