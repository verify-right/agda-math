{-# OPTIONS --safe --without-K #-}
-- p ∣ C(pᵉ, k) for 0 < k < pᵉ (p prime).
--
-- Proof: write k = pᵃ·u with p ∤ u (`NumberTheory.Valuation.factorize`);
-- k < pᵉ forces a < e. Absorption k·C(N, k) = N·C(N − 1, k − 1) with
-- N = pᵉ gives pᵃ·u·C(N, k) = pᵃ·p^(e−a)·C(N − 1, k − 1); cancel pᵃ, so
-- p ∣ u·C(N, k), and Euclid's lemma with p ∤ u gives p ∣ C(N, k).
-- The case e = 1 is `Algebra.Frobenius.prime-divides`.
-- Reference: Kummer's theorem (1852) specializes to this; Mathlib
-- `Nat.Prime.dvd_choose_pow` (Mathlib/Data/Nat/Choose/Dvd.lean).
open import Data.Nat.Base using (ℕ)
module NumberTheory.PrimePowerBinomial (q : ℕ) where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Combinatorics using (_C_)
open import Data.Nat.Divisibility using (_∣_; divides; m∣m*n; ∣-trans; *-cancelˡ-∣; ∣m⇒∣m*n)
open import Data.Nat.Primality using (Prime; euclidsLemma)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality
import Data.Integer.Properties as ℤP
open import Algebra.Frobenius ℤP.+-*-commutativeRing using (absorption)
open import NumberTheory.Valuation q using (p; Factorization; factorize; exponent; unit; equation; coprime)

prime-power-divides : Prime p → ∀ e k → 0 < k → k < p ^ e → p ∣ (p ^ e) C k
prime-power-divides pr e (suc j) _ k<N = go (p ^ e) refl (factorize (suc j))
  where
  instance p≢0 : NonZero p
  p≢0 = _
  go : ∀ N → N ≡ p ^ e → Factorization (suc j) → p ∣ N C suc j
  go zero N≡ F = ⊥-elim (≢-nonZero⁻¹ (p ^ e) {{m^n≢0 p e}} (sym N≡))
  go (suc n) N≡ (record { exponent = a ; unit = u ; equation = k≡ ; coprime = p∤u }) with euclidsLemma u (suc n C suc j) pr p∣uC
    where
    a<e : a < e
    a<e = ≰⇒> λ e≤a → <-irrefl refl (<-≤-trans k<N (≤-trans (^-monoʳ-≤ p e≤a) (≤-trans (m≤m*n (p ^ a) u {{u≢0}}) (≤-reflexive (sym k≡)))))
      where
      u≢0 : NonZero u
      u≢0 = ≢-nonZero (λ u≡0 → 0≢1+n (sym (trans k≡ (trans (cong (p ^ a *_) u≡0) (*-zeroʳ (p ^ a))))))
    d = e ∸ suc a
    e≡ : e ≡ a + suc d
    e≡ = sym (trans (+-suc a d) (m+[n∸m]≡n a<e))
    -- pᵃ·(u·C) = pᵃ·(p^(1+d)·C′).
    both : p ^ a * (u * (suc n C suc j)) ≡ p ^ a * (p ^ suc d * (n C j))
    both = begin
      p ^ a * (u * (suc n C suc j)) ≡⟨ sym (*-assoc (p ^ a) u _) ⟩
      p ^ a * u * (suc n C suc j) ≡⟨ cong (_* (suc n C suc j)) (sym k≡) ⟩
      suc j * (suc n C suc j) ≡⟨ absorption n j ⟩
      suc n * (n C j) ≡⟨ cong (_* (n C j)) (trans N≡ (trans (cong (p ^_) e≡) (^-distribˡ-+-* p a (suc d)))) ⟩
      p ^ a * p ^ suc d * (n C j) ≡⟨ *-assoc (p ^ a) _ _ ⟩
      p ^ a * (p ^ suc d * (n C j)) ∎
      where open ≡-Reasoning
    p∣uC : p ∣ u * (suc n C suc j)
    p∣uC = ∣-trans (∣m⇒∣m*n (n C j) (m∣m*n (p ^ d)))
      (*-cancelˡ-∣ (p ^ a) {{m^n≢0 p a}} (divides 1 (trans both (sym (*-identityˡ _)))))
  ... | inj₂ p∣C = p∣C
  ... | inj₁ p∣u = ⊥-elim (p∤u p∣u)
