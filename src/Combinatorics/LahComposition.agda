{-# OPTIONS --safe --without-K #-}
-- Lah numbers as a matrix product: L(n, k) = Σ_{j ≤ n} c(n, j)·S(j, k)  (`lah-product`),
-- with c the unsigned Stirling numbers of the first kind and S those of
-- the second kind (`Combinatorics.Stirling`). In basis terms: rising
-- factorials → powers (c) → falling factorials (S) composes to
-- `Combinatorics.Stirling.rising-falling` (L).
-- Proof: Q(n, k) = Σ_j c(n, j)·S(j, k) satisfies
-- Q(n+1, k) = Q(n, k−1) + (n + k)·Q(n, k), the recurrence of L.
-- Reference: Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., §1.9;
-- OEIS A271703.
module Combinatorics.LahComposition where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
import Data.Integer.Properties as ZP
open import Combinatorics.Stirling ZP.+-*-commutativeRing using (S; c₁; lah)
open import Combinatorics.SumUpTo
open ≡-Reasoning

Q : ℕ → ℕ → ℕ
Q n k = Σ≤ n (λ j → c₁ n j * S j k)

private
  Q↓ : ℕ → ℕ → ℕ
  Q↓ n zero = 0
  Q↓ n (suc k) = Q n k

  S↓ : ℕ → ℕ → ℕ
  S↓ j zero = 0
  S↓ j (suc k) = S j k

  S-step : ∀ j k → S (suc j) k ≡ S↓ j k + k * S j k
  S-step j zero = refl
  S-step j (suc k) = refl

  c-vanish : ∀ n k → n < k → c₁ n k ≡ 0
  c-vanish zero (suc k) _ = refl
  c-vanish (suc n) (suc k) (s≤s n<k) = cong₂ _+_ (c-vanish n k n<k)
    (trans (cong (n *_) (c-vanish n (suc k) (NP.m<n⇒m<1+n n<k))) (NP.*-zeroʳ n))

  first : ∀ n k → Σ≤ n (λ j → c₁ n j * S (suc j) k) ≡ Q↓ n k + k * Q n k
  first n k = trans (Σ-cong n (λ j → trans (cong (c₁ n j *_) (S-step j k)) (split (c₁ n j) (S↓ j k) k (S j k))))
    (trans (Σ-+ n _ _) (cong₂ _+_ (down k) (Σ-* n k _)))
    where
    split : ∀ c a k b → c * (a + k * b) ≡ c * a + k * (c * b)
    split = solve-∀
    down : ∀ k → Σ≤ n (λ j → c₁ n j * S↓ j k) ≡ Q↓ n k
    down zero = trans (Σ-cong n (λ j → NP.*-zeroʳ (c₁ n j))) (Σ-zero n)
    down (suc k) = refl

  -- n·Σ_{j<n} c(n, j+1)·S(j+1, k) = n·Q(n, k).
  second : ∀ n k → n * Σ≤ n (λ j → c₁ n (suc j) * S (suc j) k) ≡ n * Q n k
  second n k = sym (begin
    n * Q n k
      ≡⟨ cong (n *_) (sym (trans (cong (Q n k +_) (cong (_* S (suc n) k) (c-vanish n (suc n) (NP.n<1+n n)))) (NP.+-identityʳ _))) ⟩
    n * Σ≤ (suc n) (λ j → c₁ n j * S j k)
      ≡⟨ cong (n *_) (Σ-shift n _) ⟩
    n * (c₁ n 0 * S 0 k + Σ≤ n (λ j → c₁ n (suc j) * S (suc j) k))
      ≡⟨ NP.*-distribˡ-+ n _ _ ⟩
    n * (c₁ n 0 * S 0 k) + n * Σ≤ n (λ j → c₁ n (suc j) * S (suc j) k)
      ≡⟨ cong (_+ n * Σ≤ n (λ j → c₁ n (suc j) * S (suc j) k)) (trans (sym (NP.*-assoc n (c₁ n 0) (S 0 k))) (cong (_* S 0 k) (nc0 n))) ⟩
    n * Σ≤ n (λ j → c₁ n (suc j) * S (suc j) k) ∎)
    where
    nc0 : ∀ n → n * c₁ n 0 ≡ 0
    nc0 zero = refl
    nc0 (suc n) = NP.*-zeroʳ (suc n)

step : ∀ n k → Q (suc n) k ≡ Q↓ n k + k * Q n k + n * Q n k
step n k = begin
  Σ≤ (suc n) (λ j → c₁ (suc n) j * S j k)
    ≡⟨ Σ-shift n _ ⟩
  0 + Σ≤ n (λ j → (c₁ n j + n * c₁ n (suc j)) * S (suc j) k)
    ≡⟨ Σ-cong n (λ j → trans (NP.*-distribʳ-+ (S (suc j) k) (c₁ n j) _) (cong (c₁ n j * S (suc j) k +_) (NP.*-assoc n _ _))) ⟩
  Σ≤ n (λ j → c₁ n j * S (suc j) k + n * (c₁ n (suc j) * S (suc j) k))
    ≡⟨ trans (Σ-+ n _ _) (cong₂ _+_ (first n k) (trans (Σ-* n n _) (second n k))) ⟩
  Q↓ n k + k * Q n k + n * Q n k ∎

lah-product : ∀ n k → Q n k ≡ lah n k
lah-product zero zero = refl
lah-product zero (suc k) = refl
lah-product (suc n) zero = trans (step n zero) (trans (cong (n *_) (lah-product n zero)) (nl0 n))
  where
  nl0 : ∀ n → n * lah n 0 ≡ 0
  nl0 zero = refl
  nl0 (suc n) = NP.*-zeroʳ (suc n)
lah-product (suc n) (suc k) = trans (step n (suc k))
  (trans (cong₂ (λ a b → a + suc k * b + n * b) (lah-product n k) (lah-product n (suc k))) (arrange (lah n k) n k (lah n (suc k))))
  where
  arrange : ∀ a n k b → a + suc k * b + n * b ≡ a + (n + suc k) * b
  arrange = solve-∀

private
  _ : Q 4 2 ≡ 36
  _ = refl
