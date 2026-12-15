{-# OPTIONS --safe --without-K #-}
-- p-adic valuations of natural numbers by factorization certificates.
--
-- Fix p ≥ 2 (p = q + 2). A factorization of n is n = pᵉ·u with p ∤ u
-- (`Factorization`). Results:
--   * `factorize`: every n ≠ 0 has one, computed by repeated division;
--   * `exponent-unique`: e is determined by n (cancellation of p only, no
--     primality), so `valuation n` = e is well defined;
--   * `divides⇔`: pᵏ ∣ n ⟺ k ≤ e;
--   * `multiply`, `valuation-mul`: for p prime, v(ab) = v(a) + v(b), from
--     Euclid's lemma (p ∤ u, p ∤ u′ ⇒ p ∤ uu′).
-- Provenance: Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/Data/Nat/PadicValNat.lean, `Nat.pow_dvd_iff_le_multiplicity`;
--   Mathlib/Data/Nat/Multiplicity.lean, `Nat.Prime.emultiplicity_mul`
--   (constructive counterparts: explicit certificate instead of a
--   supremum). Used for the valuation bookkeeping of lsernau/grh-lean
--   72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Algebra/IntegralPowerSeries.lean
--   (`padicValNat` of factorials).
open import Data.Nat.Base using (ℕ)
module NumberTheory.Valuation (q : ℕ) where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Divisibility using (_∣_; divides; _∣?_; ∣-trans; *-cancelˡ-∣; n∣m*n; m∣m*n; *-monoʳ-∣)
open import Data.Nat.Primality using (Prime; euclidsLemma)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)

p : ℕ
p = suc (suc q)

record Factorization (n : ℕ) : Set where
  constructor factorization
  field
    exponent unit : ℕ
    equation : n ≡ p ^ exponent * unit
    coprime : ¬ p ∣ unit
open Factorization public

------------------------------------------------------------------------
-- Existence

private
  factorize′ : ∀ f n → n ≤ f → .{{NonZero n}} → Factorization n
  factorize′ f n h with p ∣? n
  factorize′ f n h | no p∤n = factorization 0 n (sym (+-identityʳ n)) p∤n
  factorize′ zero n h | yes _ = ⊥-elim (≢-nonZero⁻¹ n (n≤0⇒n≡0 h))
  factorize′ (suc f) n h | yes (divides m eq) =
    let instance m≢0 : NonZero m
        m≢0 = ≢-nonZero (λ m≡0 → ≢-nonZero⁻¹ n (trans eq (cong (_* p) m≡0)))
        m<n : m < n
        m<n = subst (m <_) (sym eq) (m<m*n m p (s≤s (s≤s z≤n)))
        r = factorize′ f m (≤-pred (≤-trans m<n h))
    in factorization (suc (exponent r)) (unit r)
         (trans eq (trans (cong (_* p) (equation r)) (shuffle (p ^ exponent r) (unit r))))
         (coprime r)
    where
    shuffle : ∀ a u → a * u * p ≡ p * a * u
    shuffle a u = trans (*-comm (a * u) p) (sym (*-assoc p a u))

factorize : ∀ n .{{_ : NonZero n}} → Factorization n
factorize n = factorize′ n n ≤-refl

valuation : ∀ n .{{_ : NonZero n}} → ℕ
valuation n = exponent (factorize n)

------------------------------------------------------------------------
-- Uniqueness and divisibility

private
  instance
    p≢0 : NonZero p
    p≢0 = _

  -- p^(e+1) ∣ p^e·u forces p ∣ u.
  peel : ∀ e u → p ^ suc e ∣ p ^ e * u → p ∣ u
  peel e u h = *-cancelˡ-∣ (p ^ e) {{m^n≢0 p e}} (subst (_∣ p ^ e * u) (*-comm p (p ^ e)) h)

  power-divides : ∀ k e u → k ≤ e → p ^ k ∣ p ^ e * u
  power-divides k e u k≤e = ∣-trans (subst (p ^ k ∣_) (sym (trans (cong (p ^_) (sym (m+[n∸m]≡n k≤e))) (^-distribˡ-+-* p k (e ∸ k))))
                                              (m∣m*n (p ^ (e ∸ k))))
                                     (m∣m*n u)

  power-mono : ∀ {a b} → a ≤ b → p ^ a ∣ p ^ b
  power-mono {a} {b} a≤b = subst (p ^ a ∣_) (*-identityʳ (p ^ b)) (power-divides a b 1 a≤b)

divides⇔ : ∀ {n} (F : Factorization n) k → p ^ k ∣ n ⇔ k ≤ exponent F
divides⇔ {n} (factorization e u eq cop) k = mk⇔ to from
  where
  to : p ^ k ∣ n → k ≤ e
  to h with k ≤? e
  ... | yes k≤e = k≤e
  ... | no k≰e = ⊥-elim (cop (peel e u (∣-trans (power-mono (≰⇒> k≰e)) (subst (p ^ k ∣_) eq h))))
  from : k ≤ e → p ^ k ∣ n
  from k≤e = subst (p ^ k ∣_) (sym eq) (power-divides k e u k≤e)

exponent-unique : ∀ {n} (F G : Factorization n) → exponent F ≡ exponent G
exponent-unique F G = ≤-antisym (Equivalence.to (divides⇔ G (exponent F)) (Equivalence.from (divides⇔ F (exponent F)) ≤-refl))
                                (Equivalence.to (divides⇔ F (exponent G)) (Equivalence.from (divides⇔ G (exponent G)) ≤-refl))
  where open import Function.Bundles using (module Equivalence)

------------------------------------------------------------------------
-- Multiplicativity for prime p

multiply : Prime p → ∀ {a b} → Factorization a → Factorization b → Factorization (a * b)
multiply pp {a} {b} (factorization e u eq cop) (factorization e′ u′ eq′ cop′) =
  factorization (e + e′) (u * u′)
    (trans (cong₂ _*_ eq eq′) (trans (regroup (p ^ e) (p ^ e′) u u′) (cong (_* (u * u′)) (sym (^-distribˡ-+-* p e e′)))))
    (λ h → [ cop , cop′ ]′ (euclidsLemma u u′ pp h))
  where
  open import Data.Sum.Base using ([_,_]′)
  regroup : ∀ P P′ u u′ → (P * u) * (P′ * u′) ≡ (P * P′) * (u * u′)
  regroup = solve-∀

valuation-mul : Prime p → ∀ a b .{{_ : NonZero a}} .{{_ : NonZero b}} →
  valuation (a * b) {{m*n≢0 a b}} ≡ valuation a + valuation b
valuation-mul pp a b = exponent-unique (factorize (a * b) {{m*n≢0 a b}}) (multiply pp (factorize a) (factorize b))
