{-# OPTIONS --safe --without-K #-}
-- Normalization of stay/grow recurrences on ranks.
--
-- With stay and grow weights s, g : ℕ → ℕ, define
--   G_{j+1}(0) = s(0)·G_j(0),  G_{j+1}(r+1) = s(r+1)·G_j(r+1) + g(r)·G_j(r).
-- If s(r) + g(r) = c for every r ≤ d and g(d) = 0 (no growth past d), then
--   Σ_{r ≤ d} G_{j+1}(r) = c · Σ_{r ≤ d} G_j(r)                     (`step`),
-- so the totals are c^j times the initial total (`normalization`).
-- Instances (`Punctured`): appending vectors of 𝔽_q^d to a span, a rank-r
-- span keeps its rank in q^r ways and grows in q^d − q^r ways (c = q^d,
-- the recurrence of `Combinatorics.RankGrowth`); sampling instead from
-- 𝔽_q^d ∖ {u} with u in the starting span, the stay weight is q^r − 1 and
-- c = q^d − 1, so the totals are (q^d − 1)^j (`punctured-normalization`).
-- Source: ePrint 2026/2880, Section 5.1, Lemma 2 (rank argument; the
--   punctured recurrence is a derived extension).
module Combinatorics.GrowthRecurrence where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality
open import NumberTheory.KernelCount using (total)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

module _ (s g : ℕ → ℕ) where

  G : (ℕ → ℕ) → ℕ → ℕ → ℕ
  G G₀ zero r = G₀ r
  G G₀ (suc j) zero = s 0 * G G₀ j 0
  G G₀ (suc j) (suc r) = s (suc r) * G G₀ j (suc r) + g r * G G₀ j r

  private
    -- Σ_{r<n+1} G_{j+1}(r) + g(n)·G_j(n) = Σ_{r<n+1} (s r + g r)·G_j(r).
    shifted : ∀ G₀ j n → total (suc n) (G G₀ (suc j)) + g n * G G₀ j n ≡ total (suc n) (λ r → (s r + g r) * G G₀ j r)
    shifted G₀ j zero = e (s 0) (g 0) (G G₀ j 0)
      where
      e : ∀ a b x → 0 + a * x + b * x ≡ 0 + (a + b) * x
      e = solve-∀
    shifted G₀ j (suc n) = begin
      total (suc n) (G G₀ (suc j)) + (s (suc n) * x′ + g n * x) + g (suc n) * x′
        ≡⟨ e (total (suc n) (G G₀ (suc j))) (s (suc n) * x′) (g n * x) (g (suc n) * x′) ⟩
      (total (suc n) (G G₀ (suc j)) + g n * x) + (s (suc n) * x′ + g (suc n) * x′)
        ≡⟨ cong₂ _+_ (shifted G₀ j n) (sym (*-distribʳ-+ x′ (s (suc n)) (g (suc n)))) ⟩
      total (suc n) (λ r → (s r + g r) * G G₀ j r) + (s (suc n) + g (suc n)) * x′ ∎
      where
      open ≡-Reasoning
      x = G G₀ j n
      x′ = G G₀ j (suc n)
      e : ∀ T a b c → T + (a + b) + c ≡ (T + b) + (a + c)
      e = solve-∀

  total-cong′ : ∀ n {f h : ℕ → ℕ} → (∀ r → r < n → f r ≡ h r) → total n f ≡ total n h
  total-cong′ zero _ = refl
  total-cong′ (suc n) e = cong₂ _+_ (total-cong′ n (λ r r<n → e r (m<n⇒m<1+n r<n))) (e n (n<1+n n))

  total-scale : ∀ n c (f : ℕ → ℕ) → total n (λ r → c * f r) ≡ c * total n f
  total-scale zero c f = sym (*-zeroʳ c)
  total-scale (suc n) c f = trans (cong (_+ c * f n) (total-scale n c f)) (sym (*-distribˡ-+ c _ _))

  module _ (d c : ℕ) (sum-c : ∀ r → r ≤ d → s r + g r ≡ c) (no-growth : g d ≡ 0) where

    step : ∀ G₀ j → total (suc d) (G G₀ (suc j)) ≡ c * total (suc d) (G G₀ j)
    step G₀ j = begin
      total (suc d) (G G₀ (suc j))
        ≡⟨ sym (+-identityʳ _) ⟩
      total (suc d) (G G₀ (suc j)) + 0
        ≡⟨ cong (total (suc d) (G G₀ (suc j)) +_) (sym (trans (cong (_* G G₀ j d) no-growth) refl)) ⟩
      total (suc d) (G G₀ (suc j)) + g d * G G₀ j d
        ≡⟨ shifted G₀ j d ⟩
      total (suc d) (λ r → (s r + g r) * G G₀ j r)
        ≡⟨ total-cong′ (suc d) (λ r r<sd → cong (_* G G₀ j r) (sum-c r (≤-pred r<sd))) ⟩
      total (suc d) (λ r → c * G G₀ j r)
        ≡⟨ total-scale (suc d) c (G G₀ j) ⟩
      c * total (suc d) (G G₀ j) ∎
      where open ≡-Reasoning

    normalization : ∀ G₀ j → total (suc d) (G G₀ j) ≡ c ^ j * total (suc d) G₀
    normalization G₀ zero = sym (+-identityʳ _)
    normalization G₀ (suc j) = trans (step G₀ j) (trans (cong (c *_) (normalization G₀ j)) (sym (*-assoc c (c ^ j) _)))

------------------------------------------------------------------------
-- Rank growth with the stay weight q^r − 1.

module Punctured (q d : ℕ) (q≥1 : 1 ≤ q) where

  stay grow : ℕ → ℕ
  stay r = q ^ r ∸ 1
  grow r = q ^ d ∸ q ^ r

  B : (ℕ → ℕ) → ℕ → ℕ → ℕ
  B = G stay grow

  private
    pow-mono : ∀ {m n} → m ≤ n → q ^ m ≤ q ^ n
    pow-mono m≤n = ^-monoʳ-≤ q {{>-nonZero q≥1}} m≤n

    one≤ : ∀ r → 1 ≤ q ^ r
    one≤ r = pow-mono {0} {r} z≤n

    sum-c : ∀ r → r ≤ d → stay r + grow r ≡ q ^ d ∸ 1
    sum-c r r≤d = begin
      (q ^ r ∸ 1) + (q ^ d ∸ q ^ r)   ≡⟨ sym (+-∸-comm (q ^ d ∸ q ^ r) (one≤ r)) ⟩
      (q ^ r + (q ^ d ∸ q ^ r)) ∸ 1   ≡⟨ cong (_∸ 1) (m+[n∸m]≡n (pow-mono r≤d)) ⟩
      q ^ d ∸ 1 ∎
      where open ≡-Reasoning

  -- Σ_{r ≤ d} B_j(r) = (q^d − 1)^j · Σ_{r ≤ d} B_0(r).
  punctured-normalization : ∀ B₀ j → total (suc d) (B B₀ j) ≡ (q ^ d ∸ 1) ^ j * total (suc d) B₀
  punctured-normalization = normalization stay grow d (q ^ d ∸ 1) sum-c (n∸n≡0 (q ^ d))
