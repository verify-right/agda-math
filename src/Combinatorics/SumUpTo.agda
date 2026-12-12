{-# OPTIONS --safe --without-K #-}
-- Finite sums Σ_{j ≤ m} f(j) over ℕ and their basic laws: congruence,
-- additivity, scalars, index shift and exchange of order.
module Combinatorics.SumUpTo where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality

-- Σ_{j ≤ m} f j.
Σ≤ : ℕ → (ℕ → ℕ) → ℕ
Σ≤ zero f = f 0
Σ≤ (suc m) f = Σ≤ m f + f (suc m)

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


Σ-*ʳ : ∀ m a (f : ℕ → ℕ) → Σ≤ m (λ j → f j * a) ≡ Σ≤ m f * a
Σ-*ʳ zero a f = refl
Σ-*ʳ (suc m) a f = trans (cong (_+ f (suc m) * a) (Σ-*ʳ m a f)) (sym (NP.*-distribʳ-+ a (Σ≤ m f) _))

-- Extending the range by terms that vanish: Σ_{j ≤ m + d} f = Σ_{j ≤ m} f.
Σ-extend : ∀ m d (f : ℕ → ℕ) → (∀ i → f (suc (m + i)) ≡ 0) → Σ≤ (m + d) f ≡ Σ≤ m f
Σ-extend m zero f z = cong (λ k → Σ≤ k f) (NP.+-identityʳ m)
Σ-extend m (suc d) f z = trans (cong (λ k → Σ≤ k f) (NP.+-suc m d))
  (trans (cong₂ _+_ (Σ-extend m d f z) (z d)) (NP.+-identityʳ _))
