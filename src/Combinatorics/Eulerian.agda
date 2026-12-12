{-# OPTIONS --safe --without-K #-}
-- Eulerian numbers and their row sums.
--
-- A(n, k) counts permutations of n letters with k descents; inserting
-- the letter n + 1 gives the recurrence
--   A(0, 0) = 1, A(n+1, 0) = 1,
--   A(n+1, k+1) = (k+2)·A(n, k+1) + (n − k)·A(n, k)               (`A`),
-- taken as the definition (the bijection with permutations is not
-- formalized). Then
--   Σ_{k ≤ n} A(n, k) = n!                                       (`row-sum`):
-- in the recurrence each A(n, k) is used with total weight
-- (k + 1) + (n − k) = n + 1.
-- Reference: Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., §1.4;
-- OEIS A008292 (here indexed from k = 0). TauCeti has Eulerian numbers in
-- TauCeti/Combinatorics/Enumerative/Eulerian.lean.
module Combinatorics.Eulerian where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_; s≤s; z≤n; _!; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
open import Combinatorics.SumUpTo
open ≡-Reasoning

A : ℕ → ℕ → ℕ
A zero zero = 1
A zero (suc k) = 0
A (suc n) zero = 1
A (suc n) (suc k) = suc (suc k) * A n (suc k) + (n ∸ k) * A n k

private
  A-vanish : ∀ n k → n < k → A n k ≡ 0
  A-vanish zero (suc k) _ = refl
  A-vanish (suc n) (suc k) (s≤s n<k) = cong₂ _+_
    (trans (cong (suc (suc k) *_) (A-vanish n (suc k) (NP.m<n⇒m<1+n n<k))) (NP.*-zeroʳ (suc (suc k))))
    (trans (cong (_* A n k) (NP.m≤n⇒m∸n≡0 (NP.<⇒≤ n<k))) refl)

  A-zero : ∀ n → A n 0 ≡ 1
  A-zero zero = refl
  A-zero (suc n) = refl

  Σ-cong≤ : ∀ m {f g : ℕ → ℕ} → (∀ k → k ≤ m → f k ≡ g k) → Σ≤ m f ≡ Σ≤ m g
  Σ-cong≤ zero e = e 0 z≤n
  Σ-cong≤ (suc m) e = cong₂ _+_ (Σ-cong≤ m (λ k k≤m → e k (NP.m≤n⇒m≤1+n k≤m))) (e (suc m) NP.≤-refl)

row-sum : ∀ n → Σ≤ n (A n) ≡ n !
row-sum zero = refl
row-sum (suc n) = begin
  Σ≤ (suc n) (A (suc n))
    ≡⟨ Σ-shift n _ ⟩
  1 + Σ≤ n (λ k → suc (suc k) * A n (suc k) + (n ∸ k) * A n k)
    ≡⟨ cong (1 +_) (Σ-+ n _ _) ⟩
  1 + (Σ≤ n (λ k → f (suc k)) + Σ≤ n (λ k → (n ∸ k) * A n k))
    ≡⟨ sym (NP.+-assoc 1 (Σ≤ n (λ k → f (suc k))) (Σ≤ n (λ k → (n ∸ k) * A n k))) ⟩
  (1 + Σ≤ n (λ k → f (suc k))) + Σ≤ n (λ k → (n ∸ k) * A n k)
    ≡⟨ cong (_+ Σ≤ n (λ k → (n ∸ k) * A n k)) shifted ⟩
  Σ≤ n f + Σ≤ n (λ k → (n ∸ k) * A n k)
    ≡⟨ sym (Σ-+ n _ _) ⟩
  Σ≤ n (λ k → f k + (n ∸ k) * A n k)
    ≡⟨ Σ-cong≤ n weight ⟩
  Σ≤ n (λ k → suc n * A n k)
    ≡⟨ Σ-* n (suc n) (A n) ⟩
  suc n * Σ≤ n (A n)
    ≡⟨ cong (suc n *_) (row-sum n) ⟩
  suc n * n ! ∎
  where
  f : ℕ → ℕ
  f k = suc k * A n k
  -- f(0) = 1 and f(n+1) = 0, so 1 + Σ_{k ≤ n} f(k+1) = Σ_{k ≤ n} f(k).
  shifted : 1 + Σ≤ n (λ k → f (suc k)) ≡ Σ≤ n f
  shifted = begin
    1 + Σ≤ n (λ k → f (suc k))
      ≡⟨ cong (_+ Σ≤ n (λ k → f (suc k))) (sym (trans (NP.+-identityʳ (A n 0)) (A-zero n))) ⟩
    f 0 + Σ≤ n (λ k → f (suc k))
      ≡⟨ sym (Σ-shift n f) ⟩
    Σ≤ n f + f (suc n)
      ≡⟨ cong (Σ≤ n f +_) (trans (cong (suc (suc n) *_) (A-vanish n (suc n) (NP.n<1+n n))) (NP.*-zeroʳ (suc (suc n)))) ⟩
    Σ≤ n f + 0
      ≡⟨ NP.+-identityʳ _ ⟩
    Σ≤ n f ∎
  weight : ∀ k → k ≤ n → f k + (n ∸ k) * A n k ≡ suc n * A n k
  weight k k≤n = trans (sym (NP.*-distribʳ-+ (A n k) (suc k) (n ∸ k)))
    (cong (_* A n k) (cong suc (NP.m+[n∸m]≡n k≤n)))

------------------------------------------------------------------------
-- Symmetry: A(n+1, k) = A(n+1, n − k), stated as
--   A(k + j + 1, k) = A(k + j + 1, j)                             (`symmetric`),
-- (reversing a permutation exchanges descents and ascents).
-- Proof by lexicographic induction on (k, j): in the recurrence the
-- coefficients k + 2 and (k + j + 2) − k = j + 2 trade places.

private
  -- A(m+1, m+1) = 0 and A(n+1, n) = 1.
  diagonal : ∀ m → A (suc m) (suc m) ≡ 0
  diagonal m = cong₂ _+_ (trans (cong (suc (suc m) *_) (A-vanish m (suc m) (NP.n<1+n m))) (NP.*-zeroʳ (suc (suc m))))
    (cong (_* A m m) (NP.n∸n≡0 m))

  top : ∀ n → A (suc n) n ≡ 1
  top zero = refl
  top (suc n) = trans (cong₂ _+_ (trans (cong (suc (suc n) *_) (diagonal n)) (NP.*-zeroʳ (suc (suc n))))
    (trans (cong (_* A (suc n) n) (suc-∸ n)) (trans (NP.*-identityˡ _) (top n)))) refl
    where
    suc-∸ : ∀ n → suc n ∸ n ≡ 1
    suc-∸ zero = refl
    suc-∸ (suc n) = suc-∸ n

symmetric : ∀ k j → A (suc (k + j)) k ≡ A (suc (k + j)) j
symmetric zero j = sym (top j)
symmetric (suc k) zero = trans (cong (λ m → A (suc m) (suc k)) (NP.+-identityʳ (suc k))) (trans (top (suc k)) (cong (λ m → A (suc m) 0) (sym (NP.+-identityʳ (suc k)))))
symmetric (suc k) (suc j) = begin
  suc (suc k) * A N (suc k) + (N ∸ k) * A N k
    ≡⟨ cong₂ (λ u v → suc (suc k) * u + (N ∸ k) * v) ih₂ (symmetric k (suc j)) ⟩
  suc (suc k) * A N j + (N ∸ k) * A N (suc j)
    ≡⟨ cong₂ (λ u v → u * A N j + v * A N (suc j)) (sym (gap j k)) (gap′ k j) ⟩
  (N ∸ j) * A N j + suc (suc j) * A N (suc j)
    ≡⟨ NP.+-comm ((N ∸ j) * A N j) (suc (suc j) * A N (suc j)) ⟩
  suc (suc j) * A N (suc j) + (N ∸ j) * A N j ∎
  where
  N = suc k + suc j
  ih₂ : A N (suc k) ≡ A N j
  ih₂ = subst (λ m → A m (suc k) ≡ A m j) (sym (cong suc (NP.+-suc k j))) (symmetric (suc k) j)
  -- (k + 1 + j + 1) − j = k + 2 and − k = j + 2.
  gap : ∀ j k → suc k + suc j ∸ j ≡ suc (suc k)
  gap j k = trans (cong (_∸ j) (NP.+-comm (suc k) (suc j))) (helper j k)
    where
    helper : ∀ j k → suc j + suc k ∸ j ≡ suc (suc k)
    helper zero k = refl
    helper (suc j) k = helper j k
  gap′ : ∀ k j → suc k + suc j ∸ k ≡ suc (suc j)
  gap′ zero j = refl
  gap′ (suc k) j = gap′ k j

-- One descent: A(n, 1) = 2ⁿ − n − 1, stated as A(n, 1) + n + 1 = 2ⁿ (`one-descent`).
-- From the recurrence A(n+1, 1) = 2·A(n, 1) + n.
one-descent : ∀ n → A n 1 + n + 1 ≡ 2 ^ n
one-descent zero = refl
one-descent (suc n) = begin
  2 * A n 1 + n * A n 0 + suc n + 1
    ≡⟨ cong (λ a → 2 * A n 1 + n * a + suc n + 1) (A-zero n) ⟩
  2 * A n 1 + n * 1 + suc n + 1
    ≡⟨ arrange (A n 1) n ⟩
  2 * (A n 1 + n + 1)
    ≡⟨ cong (2 *_) (one-descent n) ⟩
  2 * 2 ^ n ∎
  where
  arrange : ∀ a n → 2 * a + n * 1 + suc n + 1 ≡ 2 * (a + n + 1)
  arrange = solve-∀

private
  -- A(4, ·) = 1, 11, 11, 1.
  _ : A 4 1 ≡ 11
  _ = refl
