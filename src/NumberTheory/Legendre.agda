{-# OPTIONS --safe --without-K #-}
-- Legendre's formula: powers of p dividing n!.
--
-- Fix a base p ≥ 2 (p = q + 2). Let L(n) = ⌊n/p⌋ + L(⌊n/p⌋) and
-- s(n) = (n mod p) + s(⌊n/p⌋), the base-p digit sum. Results:
--   * L(n) = Σ_{i≥1} ⌊n/pⁱ⌋ (`legendre-sum`, with i ≤ n; later terms are 0);
--   * (p − 1)·L(n) + s(n) = n (`legendre-digits`), so
--     L(n) = (n − s_p(n))/(p − 1);
--   * p^L(n) divides n! (`legendre-divides`), with an explicit quotient;
--   * s(n) ≤ K·(p − 1) when n < p^K (`digit-sum-bound`), so
--     n − K·(p − 1) ≤ (p − 1)·L(n) ≤ n.
-- For p prime, L(n) is exactly the p-adic valuation of n!; the upper
-- bound p^(L(n)+1) ∤ n! is `NumberTheory.LegendreExact.legendre-sharp`.
-- Recursion is bounded by fuel f ≥ n, which suffices since ⌊n/p⌋ < n for
-- n ≥ 1.
-- Provenance: the factorial gain and denominator loss bookkeeping of the
--   original RH proof (`YEPEComm.lean`, `IsResidueClassZero.lean`, as
--   described in the rh-lean-roadmap reading guide) uses Legendre's
--   formula; Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/NumberTheory/Padics/PadicVal/Basic.lean, `multiplicity_factorial`;
--   Mathlib/Data/Nat/Multiplicity.lean,
--   `Nat.Prime.sub_one_mul_multiplicity_factorial` (constructive
--   counterpart: divisibility half and digit identity, for any base p ≥ 2);
--   lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/Algebra/IntegralPowerSeries.lean,
--   `New.padicValNat_factorial_mem_Icc` (cross-multiplied counterpart of
--   n/(p − 1) − K ≤ v_p(n!) ≤ n/(p − 1)).
-- Reference: A.-M. Legendre, Essai sur la théorie des nombres, 2nd ed.,
-- 1808, p. 10.
open import Data.Nat.Base using (ℕ)
module NumberTheory.Legendre (q : ℕ) where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.DivMod using (/-congʳ; m%n<n; m<n*o⇒m/o<n; _/_; _%_; m≡m%n+[m/n]*n; m/n<m; m/n/o≡m/[n*o]; m/n≤m)
open import Data.Nat.Divisibility using (_∣_; divides; ∣-trans; *-monoʳ-∣; *-pres-∣; ∣-refl; n∣m*n; m∣m*n)
open import Data.Nat.Combinatorics using (k![n∸k]!∣n!)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)
p : ℕ
p = suc (suc q)

L : ℕ → ℕ → ℕ
L zero n = 0
L (suc f) n = n / p + L f (n / p)

s : ℕ → ℕ → ℕ
s zero n = 0
s (suc f) n = n % p + s f (n / p)

legendre digit-sum : ℕ → ℕ
legendre n = L n n
digit-sum n = s n n

private
  -- ⌊n/p⌋ fits in one less unit of fuel.
  shrink : ∀ {n f} → n ≤ suc f → n / p ≤ f
  shrink {zero} h = z≤n
  shrink {suc n} {f} h = ≤-pred (≤-trans (m/n<m (suc n) p (s≤s (s≤s z≤n))) h)

  arith : ∀ m r l t → m * p ≡ m + m * suc q → suc q * l + t ≡ m →
    suc q * (m + l) + (r + t) ≡ r + m * p
  arith m r l t mp e = begin
    suc q * (m + l) + (r + t)       ≡⟨ lemma q m r l t ⟩
    r + (suc q * m + (suc q * l + t)) ≡⟨ cong (λ x → r + (suc q * m + x)) e ⟩
    r + (suc q * m + m)             ≡⟨ cong (r +_) (lemma₂ q m) ⟩
    r + m * p                       ∎
    where
    open ≡-Reasoning
    lemma : ∀ q m r l t → suc q * (m + l) + (r + t) ≡ r + (suc q * m + (suc q * l + t))
    lemma = solve-∀
    lemma₂ : ∀ q m → suc q * m + m ≡ m * suc (suc q)
    lemma₂ = solve-∀

legendre-digits′ : ∀ f n → n ≤ f → suc q * L f n + s f n ≡ n
legendre-digits′ zero zero _ = trans (+-identityʳ (q * 0)) (*-zeroʳ q)
legendre-digits′ (suc f) n h =
  trans (arith (n / p) (n % p) (L f (n / p)) (s f (n / p)) (*-suc (n / p) (suc q)) (legendre-digits′ f (n / p) (shrink h)))
        (sym (m≡m%n+[m/n]*n n p))

legendre-digits : ∀ n → suc q * legendre n + digit-sum n ≡ n
legendre-digits n = legendre-digits′ n n ≤-refl

------------------------------------------------------------------------
-- L(n) = Σ_{i<f} ⌊n / p^(i+1)⌋

-- ⌊n / pᵏ⌋.
over : ℕ → ℕ → ℕ
over n k = (n / p ^ k) {{m^n≢0 p k}}

-- Σ_{i<f} ⌊n / p^(i+1)⌋.
T : ℕ → ℕ → ℕ
T zero n = 0
T (suc f) n = T f n + over n (suc f)

private
  over-step : ∀ n k → over (n / p) k ≡ over n (suc k)
  over-step n k = m/n/o≡m/[n*o] n p (p ^ k) {{_}} {{m^n≢0 p k}} {{m^n≢0 p (suc k)}}

  T-step : ∀ f n → T f (n / p) + n / p ≡ T (suc f) n
  T-step zero n = /-congʳ {m = n} {{_}} {{m^n≢0 p 1}} (sym (*-identityʳ p))
  T-step (suc f) n = begin
    T f (n / p) + over (n / p) (suc f) + n / p   ≡⟨ +-assoc (T f (n / p)) _ _ ⟩
    T f (n / p) + (over (n / p) (suc f) + n / p) ≡⟨ cong (T f (n / p) +_) (+-comm _ (n / p)) ⟩
    T f (n / p) + (n / p + over (n / p) (suc f)) ≡⟨ sym (+-assoc (T f (n / p)) _ _) ⟩
    T f (n / p) + n / p + over (n / p) (suc f)   ≡⟨ cong₂ _+_ (T-step f n) (over-step n (suc f)) ⟩
    T (suc f) n + over n (suc (suc f))           ∎
    where open ≡-Reasoning

legendre-sum′ : ∀ f n → L f n ≡ T f n
legendre-sum′ zero n = refl
legendre-sum′ (suc f) n = trans (+-comm (n / p) _) (trans (cong (_+ n / p) (legendre-sum′ f (n / p))) (T-step f n))

legendre-sum : ∀ n → legendre n ≡ T n n
legendre-sum n = legendre-sum′ n n

------------------------------------------------------------------------
-- p^L(n) divides n!

private
  !-mono-∣ : ∀ {k n} → k ≤ n → k ! ∣ n !
  !-mono-∣ {k} {n} k≤n = ∣-trans (m∣m*n ((n ∸ k) !)) (k![n∸k]!∣n! k≤n)

  regroup : ∀ m a x → (p * x) * (suc m * a) ≡ (p + m * p) * (x * a)
  regroup m a x = lemma q m a x
    where
    lemma : ∀ q m a x → (suc (suc q) * x) * (suc m * a) ≡ (suc (suc q) + m * suc (suc q)) * (x * a)
    lemma = solve-∀

  -- pᵐ·m! divides (m·p)!.
  block : ∀ m → p ^ m * m ! ∣ (m * p) !
  block zero = ∣-refl
  block (suc m) = subst (_∣ (suc m * p) !) (sym (regroup m (m !) (p ^ m)))
    (*-pres-∣ {p + m * p} {p + m * p} {p ^ m * m !} {(suc q + m * p) !} ∣-refl
      (∣-trans (block m) (!-mono-∣ (m≤n+m (m * p) (suc q)))))

legendre-divides′ : ∀ f n → n ≤ f → p ^ L f n ∣ n !
legendre-divides′ zero zero _ = ∣-refl
legendre-divides′ (suc f) n h = subst (_∣ n !) (sym (^-distribˡ-+-* p (n / p) (L f (n / p))))
  (∣-trans (*-monoʳ-∣ (p ^ (n / p)) (legendre-divides′ f (n / p) (shrink h)))
    (∣-trans (block (n / p)) (!-mono-∣ (subst ((n / p) * p ≤_) (sym (m≡m%n+[m/n]*n n p)) (m≤n+m _ (n % p))))))

legendre-divides : ∀ n → p ^ legendre n ∣ n !
legendre-divides n = legendre-divides′ n n ≤-refl

------------------------------------------------------------------------
-- At most K digits, each at most p − 1

private
  s-zero : ∀ f → s f 0 ≡ 0
  s-zero zero = refl
  s-zero (suc f) = s-zero f

digit-sum-bound′ : ∀ f K n → n < p ^ K → s f n ≤ K * suc q
digit-sum-bound′ zero K n _ = z≤n
digit-sum-bound′ (suc f) zero zero _ = ≤-reflexive (s-zero f)
digit-sum-bound′ (suc f) zero (suc n) (s≤s ())
digit-sum-bound′ (suc f) (suc K) n n< = +-mono-≤ (≤-pred (m%n<n n p))
  (digit-sum-bound′ f K (n / p) (m<n*o⇒m/o<n (subst (n <_) (*-comm p (p ^ K)) n<)))

-- s_p(n) ≤ K·(p − 1) for n < p^K. With `legendre-digits`:
-- n − K·(p − 1) ≤ (p − 1)·L(n) ≤ n.
digit-sum-bound : ∀ K n → n < p ^ K → digit-sum n ≤ K * suc q
digit-sum-bound K n = digit-sum-bound′ n K n
