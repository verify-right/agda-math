{-# OPTIONS --safe --without-K #-}
-- Legendre's formula, exact form: for p prime, v_p(n!) = L(n).
--
-- With L(n) = ⌊n/p⌋ + L(⌊n/p⌋) from `NumberTheory.Legendre`, the
-- factorial splits as
--   n! = U(n) · p^⌊n/p⌋ · ⌊n/p⌋!                          (`split`),
-- where U(n) is the product of the m ≤ n not divisible by p (`U`): the
-- multiples p·1, …, p·⌊n/p⌋ contribute p^⌊n/p⌋·⌊n/p⌋!. For p prime,
-- p ∤ U(n) by Euclid's lemma (`U-coprime`). Recursing on ⌊n/p⌋ gives a
-- factorization n! = p^L(n)·u with p ∤ u (`factorial-factorization`), so
-- v_p(n!) = L(n) (`legendre-exact`) and p^(L(n)+1) ∤ n! (`legendre-sharp`).
-- This completes the divisibility half `Legendre.legendre-divides`.
-- Provenance: Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/Data/Nat/Multiplicity.lean, `Nat.Prime.multiplicity_factorial`
--   and `Nat.Prime.multiplicity_factorial_mul` (the split by multiples of
--   p); direct port of the statement, with the recursion of `Legendre`.
-- Reference: A.-M. Legendre, Essai sur la théorie des nombres, 2nd ed.,
-- 1808, p. 10.
open import Data.Nat.Base using (ℕ)
module NumberTheory.LegendreExact (q : ℕ) where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.DivMod using (_/_; _%_; m%n<n; m≡m%n+[m/n]*n; +-distrib-/; m<n⇒m/n≡0; m*n/n≡m; m*n%n≡0; m<n⇒m%n≡m; [m+kn]%n≡m%n)
open import Data.Nat.Divisibility using (_∣_; n∣m⇒m%n≡0; ∣1⇒≡1)
open import Data.Nat.Primality using (Prime; euclidsLemma)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (module Equivalence)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import NumberTheory.Legendre q using (L; legendre)
open import NumberTheory.Valuation q

private
  instance
    p≢0 : NonZero p
    p≢0 = _

  -- (r + k·p)/p = k for r < p.
  quotient : ∀ r k → r < p → (r + k * p) / p ≡ k
  quotient r k r<p = trans (+-distrib-/ r (k * p) (subst (_< p) (sym (trans (cong₂ _+_ (m<n⇒m%n≡m r<p) (m*n%n≡0 k p)) (+-identityʳ r))) r<p))
                           (cong₂ _+_ (m<n⇒m/n≡0 r<p) (m*n/n≡m k p))

  -- n = r + k·p with r = n mod p, k = ⌊n/p⌋.
  decompose : ∀ n → n ≡ n % p + n / p * p
  decompose n = m≡m%n+[m/n]*n n p

  -- n + 1 is a multiple of p exactly when n mod p = p − 1.
  last : ∀ n → suc (n % p) ≡ p → suc n / p ≡ suc (n / p)
  last n e = trans (cong (_/ p) (trans (cong suc (decompose n)) (cong (_+ n / p * p) e)))
                   (trans (cong (_/ p) (sym (+-identityˡ (p + n / p * p)))) (quotient 0 (suc (n / p)) (s≤s z≤n)))

  inside : ∀ n → suc (n % p) < p → suc n / p ≡ n / p
  inside n lt = trans (cong (λ t → suc t / p) (decompose n)) (quotient (suc (n % p)) (n / p) lt)

  below : ∀ n → ¬ suc (n % p) ≡ p → suc (n % p) < p
  below n ne = ≤∧≢⇒< (m%n<n n p) ne

-- The product of the m ≤ n with p ∤ m.
U : ℕ → ℕ
U zero = 1
U (suc n) with suc (n % p) ≟ p
... | yes _ = U n
... | no _ = suc n * U n

split : ∀ n → n ! ≡ U n * (p ^ (n / p) * (n / p) !)
split zero = refl
split (suc n) with suc (n % p) ≟ p
... | yes e = begin
  suc n * n !                                     ≡⟨ cong₂ _*_ multiple (split n) ⟩
  (p * suc k) * (U n * (p ^ k * k !))             ≡⟨ regroup p k (U n) (p ^ k) (k !) ⟩
  U n * (p * p ^ k * (suc k * k !))               ≡⟨ cong (λ t → U n * (p ^ t * t !)) (sym (last n e)) ⟩
  U n * (p ^ (suc n / p) * (suc n / p) !)         ∎
  where
  open ≡-Reasoning
  k = n / p
  multiple : suc n ≡ p * suc k
  multiple = trans (cong suc (decompose n)) (trans (cong (_+ k * p) e) (*-comm (suc k) p))
  regroup : ∀ p k u a f → (p * suc k) * (u * (a * f)) ≡ u * (p * a * (suc k * f))
  regroup = solve-∀
... | no ne = begin
  suc n * n !                                     ≡⟨ cong (suc n *_) (split n) ⟩
  suc n * (U n * (p ^ k * k !))                   ≡⟨ sym (*-assoc (suc n) (U n) _) ⟩
  suc n * U n * (p ^ k * k !)                     ≡⟨ cong (λ t → suc n * U n * (p ^ t * t !)) (sym (inside n (below n ne))) ⟩
  suc n * U n * (p ^ (suc n / p) * (suc n / p) !) ∎
  where
  open ≡-Reasoning
  k = n / p

U-coprime : Prime p → ∀ n → ¬ p ∣ U n
U-coprime pp zero h with ∣1⇒≡1 h
... | ()
U-coprime pp (suc n) h with suc (n % p) ≟ p
... | yes _ = U-coprime pp n h
... | no ne = [ not-multiple , U-coprime pp n ]′ (euclidsLemma (suc n) (U n) pp h)
  where
  not-multiple : ¬ p ∣ suc n
  not-multiple d with n∣m⇒m%n≡0 (suc n) p d
  ... | z = case (trans (sym z) (trans (cong (λ t → suc t % p) (decompose n))
                   (trans ([m+kn]%n≡m%n (suc (n % p)) (n / p) p) (m<n⇒m%n≡m (below n ne)))))
    where
    case : 0 ≡ suc (n % p) → _
    case ()

private
  shrink : ∀ {n f} → n ≤ suc f → n / p ≤ f
  shrink {zero} h = z≤n
  shrink {suc n} {f} h = ≤-pred (≤-trans (m/n<m (suc n) p (s≤s (s≤s z≤n))) h)
    where open import Data.Nat.DivMod using (m/n<m)

  factorization′ : Prime p → ∀ f n → n ≤ f → Σ (Factorization (n !)) (λ F → exponent F ≡ L f n)
  factorization′ pp zero zero _ = factorization 0 1 refl (λ h → case (∣1⇒≡1 h)) , refl
    where
    case : p ≡ 1 → _
    case ()
  factorization′ pp (suc f) n h with factorization′ pp f (n / p) (shrink h)
  ... | factorization e u eq cop , e≡ =
    factorization (n / p + e) (U n * u)
      (trans (split n) (trans (cong (λ t → U n * (p ^ (n / p) * t)) eq)
        (trans (regroup (U n) (p ^ (n / p)) (p ^ e) u) (cong (_* (U n * u)) (sym (^-distribˡ-+-* p (n / p) e))))))
      (λ d → [ U-coprime pp n , cop ]′ (euclidsLemma (U n) u pp d))
    , cong (n / p +_) e≡
    where
    regroup : ∀ v a b w → v * (a * (b * w)) ≡ (a * b) * (v * w)
    regroup = solve-∀

factorial-factorization : Prime p → ∀ n → Σ (Factorization (n !)) (λ F → exponent F ≡ legendre n)
factorial-factorization pp n = factorization′ pp n n ≤-refl

legendre-exact : Prime p → ∀ n → valuation (n !) {{n !≢0}} ≡ legendre n
legendre-exact pp n with factorial-factorization pp n
... | F , e≡ = trans (exponent-unique (factorize (n !) {{n !≢0}}) F) e≡

legendre-sharp : Prime p → ∀ n → ¬ p ^ suc (legendre n) ∣ n !
legendre-sharp pp n d with factorial-factorization pp n
... | F , e≡ = <-irrefl refl (subst (suc (legendre n) ≤_) e≡ (Equivalence.to (divides⇔ F (suc (legendre n))) d))
