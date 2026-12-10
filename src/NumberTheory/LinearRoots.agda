{-# OPTIONS --safe --without-K #-}
-- The congruence d·x ≡ 0 (mod N) has exactly gcd(d, N) solutions
-- x ∈ {0, …, N − 1} (`roots-count`), for N > 0.
-- Proof: with g = gcd(d, N), N = N′g and d = d′g where N′, d′ are coprime
-- (stdlib `coprime-/gcd`). Then N ∣ dx ⇔ N′ ∣ d′x ⇔ N′ ∣ x (cancel g,
-- then `coprime-divisor`), and N = g·N′ contains g multiples of N′
-- (`NumberTheory.KernelCount.multiples`).
-- Related: Mathlib `ZMod`; standard result (Ireland–Rosen, A Classical
--   Introduction to Modern Number Theory, Proposition 3.3.1).
module NumberTheory.LinearRoots where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.DivMod using (_/_; m/n*n≡m)
open import Data.Nat.Divisibility using (_∣_; _∣?_; *-cancelʳ-∣; *-monoʳ-∣; ∣-trans)
open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd[m,n]≢0)
open import Data.Nat.Coprimality using (coprime-/gcd; coprime-divisor; sym)
open import Data.Sum.Base using (inj₂)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality hiding (sym)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import NumberTheory.KernelCount using (count; count-cong; multiples)

private
  decide : ∀ {A B : Set} → (A → B) → (B → A) → (a : Dec A) (b : Dec B) → does a ≡ does b
  decide f g (yes _) (yes _) = refl
  decide f g (yes a) (no ¬b) = contradiction (f a) ¬b
    where open import Relation.Nullary.Negation using (contradiction)
  decide f g (no ¬a) (yes b) = contradiction (g b) ¬a
    where open import Relation.Nullary.Negation using (contradiction)
  decide f g (no _) (no _) = refl

  multiples′ : ∀ m .{{_ : NonZero m}} n → count (n * m) (λ x → does (m ∣? x)) ≡ n
  multiples′ (suc m) n = multiples m n

roots-count : ∀ N d .{{_ : NonZero N}} → count N (λ x → does (N ∣? d * x)) ≡ gcd d N
roots-count N d = begin
  count N (λ x → does (N ∣? d * x))
    ≡⟨ cong (λ t → count t (λ x → does (N ∣? d * x))) (trans (sym′ (m/n*n≡m (gcd[m,n]∣n d N))) (*-comm N′ g)) ⟩
  count (g * N′) (λ x → does (N ∣? d * x))
    ≡⟨ count-cong (g * N′) (λ x _ → decide (to x) (from x) (N ∣? d * x) (N′ ∣? x)) ⟩
  count (g * N′) (λ x → does (N′ ∣? x))
    ≡⟨ multiples′ N′ {{N′-nonzero}} g ⟩
  g ∎
  where
  open ≡-Reasoning
  sym′ = Relation.Binary.PropositionalEquality.sym
  g = gcd d N
  instance
    g-nonzero : NonZero g
    g-nonzero = ≢-nonZero (gcd[m,n]≢0 d N (inj₂ (≢-nonZero⁻¹ N)))
  N′ = N / g
  d′ = d / g
  N-split : N ≡ N′ * g
  N-split = sym′ (m/n*n≡m (gcd[m,n]∣n d N))
  d-split : d ≡ d′ * g
  d-split = sym′ (m/n*n≡m (gcd[m,n]∣m d N))
  N′-nonzero : NonZero N′
  N′-nonzero = ≢-nonZero (λ z → ≢-nonZero⁻¹ N (trans N-split (cong (_* g) z)))
  coprime : Data.Nat.Coprimality.Coprime N′ d′
  coprime = sym (coprime-/gcd d N)
  -- N ∣ dx ⇔ N′·g ∣ (d′x)·g.
  regroup : ∀ x → d * x ≡ (d′ * x) * g
  regroup x = trans (cong (_* x) d-split) (lemma d′ g x)
    where lemma : ∀ a b c → a * b * c ≡ a * c * b
          lemma = solve-∀
  to : ∀ x → N ∣ d * x → N′ ∣ x
  to x h = coprime-divisor coprime (*-cancelʳ-∣ g (subst₂ _∣_ N-split (regroup x) h))
  from : ∀ x → N′ ∣ x → N ∣ d * x
  from x h = subst₂ _∣_ (sym′ N-split) (sym′ (regroup x)) (*-monoˡ-∣′ h)
    where *-monoˡ-∣′ : N′ ∣ x → N′ * g ∣ d′ * x * g
          *-monoˡ-∣′ h = Data.Nat.Divisibility.*-monoˡ-∣ g (∣-trans h (Data.Nat.Divisibility.n∣m*n d′))
