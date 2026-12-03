{-# OPTIONS --safe --without-K #-}
-- Extended Euclidean algorithm with a Bézout certificate.
-- For integers a, b it returns g ≥ 0, cofactors a′, b′ with a = g·a′,
-- b = g·b′, and s, t with s·a′ + t·b′ = 1. Hence g = s·a + t·b is a
-- greatest common divisor, and [[s, t], [-b′, a′]] is a unimodular
-- matrix sending (a, b) to (g, 0).
module Integer.Bezout where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_%_; _/_; m≡m%n+[m/n]*n; m%n<n)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; -_; _-_; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Tactic.RingSolver as NS using ()
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; cong; cong₂; sym; trans)

-- Certificate on magnitudes.
record Bezoutℕ (m n : ℕ) : Set where
  constructor bezoutℕ
  field
    gcd m′ n′ : ℕ
    x y : ℤ
    m≡ : m ≡ gcd ℕ.* m′
    n≡ : n ≡ gcd ℕ.* n′
    unit : x ℤ.* + m′ ℤ.+ y ℤ.* + n′ ≡ + 1

private
  step-unit : ∀ x y q n r → y ℤ.* (q ℤ.* n ℤ.+ r) ℤ.+ (x - q ℤ.* y) ℤ.* n ≡ x ℤ.* n ℤ.+ y ℤ.* r
  step-unit = solve-∀

  step-div : ∀ d q n r → d ℕ.* r ℕ.+ q ℕ.* (d ℕ.* n) ≡ d ℕ.* (q ℕ.* n ℕ.+ r)
  step-div = NS.solve-∀

-- Euclid's recursion on (m, n) ↦ (n, m mod n); the bound n < fuel decreases.
euclid : ∀ fuel m n → n < fuel → Bezoutℕ m n
euclid (suc f) zero zero _ = bezoutℕ 0 1 0 (+ 1) (+ 0) refl refl refl
euclid (suc f) (suc m) zero _ =
  bezoutℕ (suc m) 1 0 (+ 1) (+ 0) (sym (NP.*-identityʳ (suc m))) (sym (NP.*-zeroʳ (suc m))) refl
euclid (suc f) m (suc n) (s≤s n<f) with euclid f (suc n) (m % suc n) (NP.<-≤-trans (m%n<n m (suc n)) n<f)
... | bezoutℕ d n₁ r₁ x y n≡ r≡ u =
  bezoutℕ d (m / suc n ℕ.* n₁ ℕ.+ r₁) n₁ y (x - + (m / suc n) ℤ.* y) m≡ n≡ unit
  where
  q = m / suc n
  m≡ : m ≡ d ℕ.* (q ℕ.* n₁ ℕ.+ r₁)
  m≡ = trans (m≡m%n+[m/n]*n m (suc n))
    (trans (cong₂ (λ r k → r ℕ.+ q ℕ.* k) r≡ n≡) (step-div d q n₁ r₁))
  unit : y ℤ.* + (q ℕ.* n₁ ℕ.+ r₁) ℤ.+ (x - + q ℤ.* y) ℤ.* + n₁ ≡ + 1
  unit = trans (cong (λ k → y ℤ.* k ℤ.+ (x - + q ℤ.* y) ℤ.* + n₁)
      (trans (ZP.pos-+ (q ℕ.* n₁) r₁) (cong (ℤ._+ + r₁) (ZP.pos-* q n₁))))
    (trans (step-unit x y (+ q) (+ n₁) (+ r₁)) u)

bezoutℕ-of : ∀ m n → Bezoutℕ m n
bezoutℕ-of m n = euclid (suc n) m n (s≤s NP.≤-refl)

-- The integer certificate.
record Bezout (a b : ℤ) : Set where
  constructor bezout
  field
    gcd : ℕ
    a′ b′ s t : ℤ
    a≡ : a ≡ + gcd ℤ.* a′
    b≡ : b ≡ + gcd ℤ.* b′
    unit : s ℤ.* a′ ℤ.+ t ℤ.* b′ ≡ + 1

private
  -- Signs: a = σ·|a| with σ = ±1 chosen by the constructor of a.
  sgn : ℤ → ℤ → ℤ
  sgn (+ _) x = x
  sgn -[1+ _ ] x = - x

  sgn-sgn : ∀ a x y → sgn a x ℤ.* sgn a y ≡ x ℤ.* y
  sgn-sgn (+ _) x y = refl
  sgn-sgn -[1+ _ ] x y = trans (sym (ZP.neg-distribˡ-* x (- y)))
    (cong -_ (trans (sym (ZP.neg-distribʳ-* x y)) refl) ⟨ trans ⟩ ZP.neg-involutive (x ℤ.* y))
    where open import Function.Base using (_⟨_⟩_)

  sgn-mag : ∀ a d m′ → ∣ a ∣ ≡ d ℕ.* m′ → a ≡ + d ℤ.* sgn a (+ m′)
  sgn-mag (+ k) d m′ e = trans (cong +_ e) (ZP.pos-* d m′)
  sgn-mag -[1+ k ] d m′ e = trans (cong (λ v → - (+ v)) e)
    (trans (cong -_ (ZP.pos-* d m′)) (ZP.neg-distribʳ-* (+ d) (+ m′)))

bezout-of : ∀ a b → Bezout a b
bezout-of a b with bezoutℕ-of ∣ a ∣ ∣ b ∣
... | bezoutℕ d m′ n′ x y m≡ n≡ u =
  bezout d (sgn a (+ m′)) (sgn b (+ n′)) (sgn a x) (sgn b y)
    (sgn-mag a d m′ m≡) (sgn-mag b d n′ n≡)
    (trans (cong₂ ℤ._+_ (sgn-sgn a x (+ m′)) (sgn-sgn b y (+ n′))) u)
