{-# OPTIONS --safe --without-K #-}
-- Derangement numbers.
--
-- D(n) counts permutations of n letters without fixed points. Removing the
-- image of the last letter gives Euler's recurrence
--   D(0) = 1, D(1) = 0, D(n + 2) = (n + 1)·(D(n + 1) + D(n))     (`D`),
-- taken as the definition here (the bijection with permutations is not
-- formalized). Then
--   D(n + 1) = (n + 1)·D(n) + (−1)ⁿ⁺¹                            (`alternating`),
-- whose unfolding is the inclusion–exclusion formula
--   D(n) = Σ_{i ≤ n} (−1)^(n−i)·n!/(n − i)!               (`inclusion-exclusion`).
-- Reference: L. Comtet, Advanced Combinatorics (1974), §4.2;
-- OEIS A000166.
module Combinatorics.Derangements where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _*_; 1ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality

D : ℕ → ℕ
D zero = 1
D (suc zero) = 0
D (suc (suc n)) = suc n ℕ.* (D (suc n) ℕ.+ D n)

-- (−1)ⁿ.
sign : ℕ → ℤ
sign zero = 1ℤ
sign (suc n) = - sign n

alternating : ∀ n → + D (suc n) ≡ + suc n * + D n + sign (suc n)
alternating zero = refl
alternating (suc n) = begin
  + (suc n ℕ.* (D (suc n) ℕ.+ D n))
    ≡⟨ trans (ZP.pos-* (suc n) _) (cong (+ suc n *_) (ZP.pos-+ (D (suc n)) (D n))) ⟩
  + suc n * (+ D (suc n) + + D n)
    ≡⟨ cong (λ t → + suc n * (t + + D n)) (alternating n) ⟩
  + suc n * ((+ suc n * + D n + sign (suc n)) + + D n)
    ≡⟨ arith (+ suc n) (+ D n) (sign (suc n)) ⟩
  (+ suc n + 1ℤ) * ((+ suc n * + D n + sign (suc n))) + - sign (suc n)
    ≡⟨ cong₂ (λ a b → a * b + - sign (suc n)) (ZP.+-comm (+ suc n) 1ℤ) (sym (alternating n)) ⟩
  + suc (suc n) * + D (suc n) + sign (suc (suc n)) ∎
  where
  open ≡-Reasoning
  arith : ∀ m d s → m * ((m * d + s) + d) ≡ (m + 1ℤ) * (m * d + s) + - s
  arith = solve-∀

-- n!/(n − i)! = n(n − 1)⋯(n − i + 1).
falling : ℕ → ℕ → ℕ
falling n zero = 1
falling zero (suc i) = 0
falling (suc n) (suc i) = suc n ℕ.* falling n i

-- Σ_{i ≤ m} f i.
up : ℕ → (ℕ → ℤ) → ℤ
up zero f = f 0
up (suc m) f = up m f + f (suc m)

private
  up-shift : ∀ m (f : ℕ → ℤ) → up (suc m) f ≡ f 0 + up m (λ i → f (suc i))
  up-shift zero f = refl
  up-shift (suc m) f = trans (cong (_+ f (suc (suc m))) (up-shift m f)) (ZP.+-assoc (f 0) _ _)

  up-cong : ∀ m {f g : ℕ → ℤ} → (∀ i → f i ≡ g i) → up m f ≡ up m g
  up-cong zero e = e 0
  up-cong (suc m) e = cong₂ _+_ (up-cong m e) (e (suc m))

  up-*ˡ : ∀ m c (f : ℕ → ℤ) → up m (λ i → c * f i) ≡ c * up m f
  up-*ˡ zero c f = refl
  up-*ˡ (suc m) c f = trans (cong (_+ c * f (suc m)) (up-*ˡ m c f)) (sym (ZP.*-distribˡ-+ c (up m f) _))

-- D(n) = Σ_{i ≤ n} (−1)^(n−i)·n!/(n − i)!.
inclusion-exclusion : ∀ n → + D n ≡ up n (λ i → sign (n ℕ.∸ i) * + falling n i)
inclusion-exclusion zero = refl
inclusion-exclusion (suc n) = begin
  + D (suc n)
    ≡⟨ alternating n ⟩
  + suc n * + D n + sign (suc n)
    ≡⟨ cong (λ t → + suc n * t + sign (suc n)) (inclusion-exclusion n) ⟩
  + suc n * up n (λ i → sign (n ℕ.∸ i) * + falling n i) + sign (suc n)
    ≡⟨ ZP.+-comm _ (sign (suc n)) ⟩
  sign (suc n) + + suc n * up n (λ i → sign (n ℕ.∸ i) * + falling n i)
    ≡⟨ cong₂ _+_ (sym (ZP.*-identityʳ (sign (suc n)))) (trans (sym (up-*ˡ n (+ suc n) _)) (up-cong n step)) ⟩
  sign (suc n) * 1ℤ + up n (λ i → sign (n ℕ.∸ i) * + falling (suc n) (suc i))
    ≡⟨ sym (up-shift n (λ i → sign (suc n ℕ.∸ i) * + falling (suc n) i)) ⟩
  up (suc n) (λ i → sign (suc n ℕ.∸ i) * + falling (suc n) i) ∎
  where
  open ≡-Reasoning
  step : ∀ i → + suc n * (sign (n ℕ.∸ i) * + falling n i) ≡ sign (n ℕ.∸ i) * + falling (suc n) (suc i)
  step i = trans (swap (+ suc n) (sign (n ℕ.∸ i)) (+ falling n i)) (cong (sign (n ℕ.∸ i) *_) (sym (ZP.pos-* (suc n) (falling n i))))
    where
    swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
    swap = solve-∀

private
  _ : D 5 ≡ 44
  _ = refl
