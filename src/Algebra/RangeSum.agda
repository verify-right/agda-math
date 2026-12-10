{-# OPTIONS --safe --without-K #-}
-- Sums and products over ranges of naturals, Σ_{j<n} f j and ∏_{j<n} f j,
-- in a semiring. Recursion on n peels off the first term, so shifting
-- the index (f ↦ f ∘ suc) is definitional; `sum-last` and `sum-split`
-- give the other decompositions.
open import Algebra.Bundles using (Semiring)
module Algebra.RangeSum {c ℓ} (R : Semiring c ℓ) where

open Semiring R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Algebra.Properties.Semiring.Mult R using (_×_)
open import Algebra.Properties.CommutativeMonoid +-commutativeMonoid using (interchange)

sum product : ℕ → (ℕ → Carrier) → Carrier
sum zero f = 0#
sum (suc n) f = f 0 + sum n (λ j → f (suc j))
product zero f = 1#
product (suc n) f = f 0 * product n (λ j → f (suc j))

sum-cong : ∀ n {f g} → (∀ j → f j ≈ g j) → sum n f ≈ sum n g
sum-cong zero h = refl
sum-cong (suc n) h = +-cong (h 0) (sum-cong n (λ j → h (suc j)))

product-cong : ∀ n {f g} → (∀ j → f j ≈ g j) → product n f ≈ product n g
product-cong zero h = refl
product-cong (suc n) h = *-cong (h 0) (product-cong n (λ j → h (suc j)))

sum-+ : ∀ n f g → sum n (λ j → f j + g j) ≈ sum n f + sum n g
sum-+ zero f g = sym (+-identityˡ 0#)
sum-+ (suc n) f g = trans (+-congˡ (sum-+ n _ _)) (interchange _ _ _ _)

-- x · Σ f = Σ x·f and (Σ f) · x = Σ f·x.
sum-scaleˡ : ∀ n x f → sum n (λ j → x * f j) ≈ x * sum n f
sum-scaleˡ zero x f = sym (zeroʳ x)
sum-scaleˡ (suc n) x f = trans (+-congˡ (sum-scaleˡ n x _)) (sym (distribˡ x _ _))

sum-scaleʳ : ∀ n x f → sum n (λ j → f j * x) ≈ sum n f * x
sum-scaleʳ zero x f = sym (zeroˡ x)
sum-scaleʳ (suc n) x f = trans (+-congˡ (sum-scaleʳ n x _)) (sym (distribʳ x _ _))

sum-last : ∀ n f → sum (suc n) f ≈ sum n f + f n
sum-last zero f = trans (+-identityʳ _) (sym (+-identityˡ _))
sum-last (suc n) f = trans (+-congˡ (sum-last n _)) (sym (+-assoc _ _ _))

-- Σ_{j<a+b} f j = Σ_{j<a} f j + Σ_{j<b} f (a + j).
sum-split : ∀ a b f → sum (a ℕ.+ b) f ≈ sum a f + sum b (λ j → f (a ℕ.+ j))
sum-split zero b f = sym (+-identityˡ _)
sum-split (suc a) b f = trans (+-congˡ (sum-split a b _)) (sym (+-assoc _ _ _))

sum-const : ∀ n x → sum n (λ _ → x) ≈ n × x
sum-const zero x = refl
sum-const (suc n) x = +-congˡ (sum-const n x)

sum-zero : ∀ n → sum n (λ _ → 0#) ≈ 0#
sum-zero zero = refl
sum-zero (suc n) = trans (+-identityˡ _) (sum-zero n)

-- Fubini: Σ_{i<m} Σ_{j<n} f i j = Σ_{j<n} Σ_{i<m} f i j.
sum-swap : ∀ m n (f : ℕ → ℕ → Carrier) → sum m (λ i → sum n (f i)) ≈ sum n (λ j → sum m (λ i → f i j))
sum-swap zero n f = sym (sum-zero n)
sum-swap (suc m) n f = trans (+-congˡ (sum-swap m n (λ i → f (suc i)))) (sym (sum-+ n (f 0) _))
