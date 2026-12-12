{-# OPTIONS --safe --without-K #-}
-- Row sums of Stirling numbers of the first kind: Σ_k c(n, k) = n!, and the
-- signed sums Σ_k (−1)^{n+k}·c(n, k) vanish for n ≥ 2 (`signed-row-sum`).
--
-- Evaluate `Combinatorics.Stirling.rising-power` over ℤ at x = 1:
-- 1·2⋯n = Σ_k c(n, k)·1ᵏ. Combinatorially, both sides count permutations
-- of n letters (c(n, k) counts those with k cycles).
-- Reference: Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., §1.3.
module Combinatorics.StirlingRowSum where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _!)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality
open import Combinatorics.Stirling ZP.+-*-commutativeRing as S using (c₁; rising; up; rising-power)
open import Algebra.Properties.Semiring.Exp ZP.+-*-semiring using (_^_)
open import Algebra.Properties.Semiring.Mult ZP.+-*-semiring renaming (_×_ to _·_) using ()

private
  1^ : ∀ k → (+ 1) ^ k ≡ + 1
  1^ zero = refl
  1^ (suc k) = cong ((+ 1) ℤ.*_) (1^ k)

  ·1 : ∀ m → m · (+ 1) ≡ + m
  ·1 zero = refl
  ·1 (suc m) = trans (cong (ℤ._+_ (+ 1)) (·1 m)) refl

  rising-1 : ∀ n → rising n (+ 1) ≡ + (n !)
  rising-1 zero = refl
  rising-1 (suc n) = begin
    rising n (+ 1) ℤ.* ℤ._+_ (+ 1) (n · (+ 1))
      ≡⟨ cong₂ (λ a b → a ℤ.* ℤ._+_ (+ 1) b) (rising-1 n) (·1 n) ⟩
    + (n !) ℤ.* + suc n
      ≡⟨ trans (ZP.*-comm (+ (n !)) (+ suc n)) (sym (ZP.pos-* (suc n) (n !))) ⟩
    + (suc n !) ∎
    where open ≡-Reasoning

  ℕup : ℕ → (ℕ → ℕ) → ℕ
  ℕup zero f = f 0
  ℕup (suc m) f = ℕup m f ℕ.+ f (suc m)

  up-+ : ∀ m (f : ℕ → ℕ) → up m (λ k → + f k) ≡ + ℕup m f
  up-+ zero f = refl
  up-+ (suc m) f = cong (λ z → ℤ._+_ z (+ f (suc m))) (up-+ m f)

-- Σ_{k ≤ n} c(n, k) = n!.
row-sum : ∀ n → ℕup n (c₁ n) ≡ n !
row-sum n = ZP.+-injective (begin
  + ℕup n (c₁ n)
    ≡⟨ sym (up-+ n (c₁ n)) ⟩
  up n (λ k → + c₁ n k)
    ≡⟨ sym (up-ext n (λ k → trans (cong (c₁ n k ·_) (1^ k)) (·1 (c₁ n k)))) ⟩
  up n (λ k → c₁ n k · (+ 1) ^ k)
    ≡⟨ sym (rising-power′ n) ⟩
  rising n (+ 1)
    ≡⟨ rising-1 n ⟩
  + (n !) ∎)
  where
  open ≡-Reasoning
  up-ext : ∀ m {f g : ℕ → ℤ} → (∀ k → f k ≡ g k) → up m f ≡ up m g
  up-ext zero e = e 0
  up-ext (suc m) e = cong₂ ℤ._+_ (up-ext m e) (e (suc m))
  rising-power′ : ∀ n → rising n (+ 1) ≡ up n (λ k → c₁ n k · (+ 1) ^ k)
  rising-power′ n = rising-power n (+ 1)

private
  _ : ℕup 4 (c₁ 4) ≡ 24
  _ = refl

-- Signed row sums: Σ_k (−1)^{n+k}·c(n, k) = (1)_n, which is 0 for n ≥ 2:
-- evaluate `Combinatorics.Stirling.falling-power` at x = 1.
open import Combinatorics.Stirling ZP.+-*-commutativeRing using (falling; falling-power; sgn)

signed-row-sum : ∀ n → up (suc (suc n)) (λ k → (sgn (suc (suc n)) ℤ.* sgn k) ℤ.* (c₁ (suc (suc n)) k · (+ 1) ^ k)) ≡ + 0
signed-row-sum n = trans (sym (falling-power (suc (suc n)) (+ 1))) (falling-one n)
  where
  falling-one : ∀ n → falling (suc (suc n)) (+ 1) ≡ + 0
  falling-one zero = refl
  falling-one (suc n) = trans (cong (λ t → t ℤ.* (+ 1 ℤ.- (suc (suc n) · (+ 1)))) (falling-one n)) (ZP.*-zeroˡ (+ 1 ℤ.- (suc (suc n) · (+ 1))))

private
  _ : up 3 (λ k → ℤ.+ c₁ 3 k) ≡ + 6
  _ = refl
