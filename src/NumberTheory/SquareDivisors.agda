{-# OPTIONS --safe --without-K #-}

-- The divisors of p² for a prime p are 1, p and p².
--
-- If d e = p², then p divides d or e (Euclid's lemma); cancelling p
-- leaves a divisor of p, which is 1 or p.
module NumberTheory.SquareDivisors where

open import Data.Nat.Base using (ℕ; _*_; NonZero; nonTrivial⇒nonZero)
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Nat.Primality using (Prime; prime; euclidsLemma; prime⇒irreducible)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

square-divisors : ∀ {p d} → Prime p → d ∣ p * p → d ≡ 1 ⊎ d ≡ p ⊎ d ≡ p * p
square-divisors {p} {d} pp@(prime _) (divides e pp≡ed)
  with euclidsLemma e d pp (divides p (sym pp≡ed))
... | inj₂ (divides a d≡ap) with prime⇒irreducible pp (divides e p≡ea)
  where
  instance _ = nonTrivial⇒nonZero p
  p≡ea : p ≡ e * a
  p≡ea = ℕP.*-cancelʳ-≡ p (e * a) p (trans pp≡ed
           (trans (cong (e *_) d≡ap) (assoc e a p)))
    where
    assoc : ∀ e a p → e * (a * p) ≡ e * a * p
    assoc = solve-∀
...   | inj₁ a≡1 = inj₂ (inj₁ (trans d≡ap (trans (cong (_* p) a≡1) (ℕP.*-identityˡ p))))
...   | inj₂ a≡p = inj₂ (inj₂ (trans d≡ap (cong (_* p) a≡p)))
square-divisors {p} {d} pp@(prime _) (divides e pp≡ed)
  | inj₁ (divides b e≡bp) with prime⇒irreducible pp (divides b p≡bd)
  where
  instance _ = nonTrivial⇒nonZero p
  p≡bd : p ≡ b * d
  p≡bd = ℕP.*-cancelʳ-≡ p (b * d) p (trans pp≡ed
           (trans (cong (_* d) e≡bp) (swap b p d)))
    where
    swap : ∀ b p d → b * p * d ≡ b * d * p
    swap = solve-∀
...   | inj₁ d≡1 = inj₁ d≡1
...   | inj₂ d≡p = inj₂ (inj₁ d≡p)
