{-# OPTIONS --safe --without-K #-}
-- Additive energy of an interval.
--
-- For the interval I = {0, …, m − 1} and a shift h ≥ 0,
--   C_h = #{a < m : a + h < m} = m − h                       (`interval-overlap`).
-- When 2m − 1 ≤ n the interval does not wrap in ℤ/n, the shifts ±h give the
-- same overlap, and the ordered energy E = Σ_h C_h² (agda-finite-fourier
-- `Fourier.MixedEnergy.energy-corr`) is
--   E = m² + 2·Σ_{h=1}^{m−1} (m − h)²,   3E = 2m³ + m          (`energy`).
-- Its nontrivial part is Y = E − (2m² − m) = 2m(m − 1)(m − 2)/3, the
-- planted-interval lower bound of the HQC seed-free report, §3.
-- Source: HQC seed-free moments report, §3; elementary.
module Combinatorics.IntervalEnergy where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _<ᵇ_; _<_; _⊓_)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Reflects using (ofʸ; ofⁿ)
open import Data.Empty using (⊥-elim)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Relation.Binary.PropositionalEquality

-- Σ_{a < m} f a.
Σ< : ℕ → (ℕ → ℕ) → ℕ
Σ< zero f = 0
Σ< (suc m) f = Σ< m f + f m

-- #{a < m : a + h < m}.
overlap-count : ℕ → ℕ → ℕ
overlap-count m h = Σ< m (λ a → if (a + h) <ᵇ m then 1 else 0)

-- Σ_{h=1}^{m−1} (m − h)² = Σ_{k<m} k².
squares : ℕ → ℕ
squares m = Σ< m (λ k → k * k)

energy-value : ℕ → ℕ
energy-value m = m * m + 2 * squares m

-- 3·Σ_{k<m} k² = (m − 1)m(2m − 1), in the form 6·Σ = 2m³ − 3m² + m.
private
  six-squares : ∀ m → 6 * squares m + 3 * (m * m) ≡ 2 * (m * m * m) + m
  six-squares zero = refl
  six-squares (suc m) = begin
    6 * (squares m + m * m) + 3 * (suc m * suc m)
      ≡⟨ arrange m (squares m) ⟩
    (6 * squares m + 3 * (m * m)) + (6 * (m * m) + 6 * m + 3)
      ≡⟨ cong (_+ (6 * (m * m) + 6 * m + 3)) (six-squares m) ⟩
    (2 * (m * m * m) + m) + (6 * (m * m) + 6 * m + 3)
      ≡⟨ close m ⟩
    2 * (suc m * suc m * suc m) + suc m ∎
    where
    open ≡-Reasoning
    arrange : ∀ m s → 6 * (s + m * m) + 3 * (suc m * suc m) ≡ (6 * s + 3 * (m * m)) + (6 * (m * m) + 6 * m + 3)
    arrange = solve-∀
    close : ∀ m → (2 * (m * m * m) + m) + (6 * (m * m) + 6 * m + 3) ≡ 2 * (suc m * suc m * suc m) + suc m
    close = solve-∀

-- 3E = 2m³ + m.
energy : ∀ m → 3 * energy-value m ≡ 2 * (m * m * m) + m
energy m = trans (arrange (m * m) (squares m)) (six-squares m)
  where
  arrange : ∀ q s → 3 * (q + 2 * s) ≡ 6 * s + 3 * q
  arrange = solve-∀

private
  ind : ℕ → ℕ → ℕ
  ind a t = if a <ᵇ t then 1 else 0

  -- [a + h < m] = [a < m − h].
  shift-test : ∀ a h m → ((a + h) <ᵇ m) ≡ (a <ᵇ (m ∸ h))
  shift-test a h m with (a + h) <ᵇ m | NP.<ᵇ-reflects-< (a + h) m | a <ᵇ (m ∸ h) | NP.<ᵇ-reflects-< a (m ∸ h)
  ... | true | ofʸ _ | true | ofʸ _ = refl
  ... | false | ofⁿ _ | false | ofⁿ _ = refl
  ... | true | ofʸ p | false | ofⁿ ¬q = ⊥-elim (¬q (NP.m+n≤o⇒m≤o∸n (suc a) p))
  ... | false | ofⁿ ¬p | true | ofʸ q with h NP.≤? m
  ...   | yes h≤m = ⊥-elim (¬p (NP.m≤o∸n⇒m+n≤o (suc a) h≤m q))
  ...   | no h≰m = ⊥-elim (NP.n≮0 (subst (a <_) (NP.m≤n⇒m∸n≡0 (NP.<⇒≤ (NP.≰⇒> h≰m))) q))

  -- Σ_{a<k} [a < t] = min(k, t).
  below : ∀ k t → Σ< k (λ a → ind a t) ≡ k ⊓ t
  below zero t = refl
  below (suc k) t with k <ᵇ t | NP.<ᵇ-reflects-< k t
  ... | true | ofʸ k<t = trans (cong (_+ 1) (trans (below k t) (NP.m≤n⇒m⊓n≡m (NP.<⇒≤ k<t))))
      (trans (NP.+-comm k 1) (sym (NP.m≤n⇒m⊓n≡m k<t)))
  ... | false | ofⁿ k≮t = trans (NP.+-identityʳ _) (trans (below k t) (trans (NP.m≥n⇒m⊓n≡n t≤k) (sym (NP.m≥n⇒m⊓n≡n (NP.m≤n⇒m≤1+n t≤k)))))
    where t≤k = NP.≮⇒≥ k≮t

-- C_h = m − h.
interval-overlap : ∀ m h → overlap-count m h ≡ m ∸ h
interval-overlap m h = trans (tests m) (trans (below m (m ∸ h)) (NP.m≥n⇒m⊓n≡n (NP.m∸n≤m m h)))
  where
  tests : ∀ k → Σ< k (λ a → if (a + h) <ᵇ m then 1 else 0) ≡ Σ< k (λ a → ind a (m ∸ h))
  tests zero = refl
  tests (suc k) = cong₂ _+_ (tests k) (cong (λ b → if b then 1 else 0) (shift-test k h m))
