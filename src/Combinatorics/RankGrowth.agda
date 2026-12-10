{-# OPTIONS --safe --without-K #-}
-- Rank growth when appending vectors to a subspace of 𝔽_q^d.
--
-- A rank-r subspace has q^r elements, so a new vector keeps the rank in
-- q^r ways and raises it by one in q^d − q^r ways. Starting from rank r₀,
-- the number A_j(r) of ordered j-tuples ending at rank r satisfies
--   A_0(r) = [r = r₀],
--   A_{j+1}(0) = A_j(0),  A_{j+1}(r+1) = q^(r+1)·A_j(r+1) + (q^d − q^r)·A_j(r)
-- (`A`). The recurrence alone gives Σ_{r ≤ d} A_j(r) = q^(dj) for r₀ ≤ d
-- (`normalization`). The counting interpretation is checked on small
-- cases in the example by exhaustive enumeration of reduced echelon forms.
-- Source: ePrint 2026/2880, Section 5.1, Lemma 2 (rank argument; the exact
--   recurrence is a derived extension).
open import Data.Nat.Base using (ℕ)
module Combinatorics.RankGrowth (q d : ℕ) where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (yes; no)
open import NumberTheory.KernelCount using (total; total-cong)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

A : ℕ → ℕ → ℕ → ℕ
A r₀ zero r with r ≟ r₀
... | yes _ = 1
... | no _ = 0
A r₀ (suc j) zero = A r₀ j zero
A r₀ (suc j) (suc r) = q ^ suc r * A r₀ j (suc r) + (q ^ d ∸ q ^ r) * A r₀ j r

private
  bottom : ∀ n (g : ℕ → ℕ) → total (suc n) g ≡ g 0 + total n (λ r → g (suc r))
  bottom zero g = +-comm 0 (g 0)
  bottom (suc n) g = trans (cong (_+ g (suc n)) (bottom n g)) (+-assoc (g 0) _ _)

  pow-mono : 1 ≤ q → ∀ {m n} → m ≤ n → q ^ m ≤ q ^ n
  pow-mono q≥1 {m} {n} m≤n = ^-monoʳ-≤ q {{>-nonZero q≥1}} m≤n
    where open import Data.Nat.Properties using (^-monoʳ-≤)

  -- Telescoping: f 0 + Σ_{r<n} [q^(r+1) f(r+1) + (q^d − q^r) f r] = Σ_{r<n} q^d f r + q^n f n.
  telescope : 1 ≤ q → ∀ (f : ℕ → ℕ) n → n ≤ d →
    f 0 + total n (λ r → q ^ suc r * f (suc r) + (q ^ d ∸ q ^ r) * f r) ≡ total n (λ r → q ^ d * f r) + q ^ n * f n
  telescope q≥1 f zero _ = trans (+-identityʳ (f 0)) (sym (trans (+-identityˡ _) (*-identityˡ (f 0))))
  telescope q≥1 f (suc n) n<d = begin
    f 0 + (T + (q ^ suc n * f (suc n) + (q ^ d ∸ q ^ n) * f n))
      ≡⟨ sym (+-assoc (f 0) T _) ⟩
    f 0 + T + (q ^ suc n * f (suc n) + (q ^ d ∸ q ^ n) * f n)
      ≡⟨ cong (_+ (q ^ suc n * f (suc n) + (q ^ d ∸ q ^ n) * f n)) (telescope q≥1 f n (≤-trans (n≤1+n n) n<d)) ⟩
    Σ + q ^ n * f n + (q ^ suc n * f (suc n) + (q ^ d ∸ q ^ n) * f n)
      ≡⟨ e Σ (q ^ n * f n) (q ^ suc n * f (suc n)) ((q ^ d ∸ q ^ n) * f n) ⟩
    Σ + (q ^ n * f n + (q ^ d ∸ q ^ n) * f n) + q ^ suc n * f (suc n)
      ≡⟨ cong (λ t → Σ + t + q ^ suc n * f (suc n)) (trans (sym (*-distribʳ-+ (f n) (q ^ n) _)) (cong (_* f n) (m+[n∸m]≡n (pow-mono q≥1 (≤-trans (n≤1+n n) n<d))))) ⟩
    Σ + q ^ d * f n + q ^ suc n * f (suc n) ∎
    where
    open ≡-Reasoning
    T = total n (λ r → q ^ suc r * f (suc r) + (q ^ d ∸ q ^ r) * f r)
    Σ = total n (λ r → q ^ d * f r)
    e : ∀ a b c x → a + b + (c + x) ≡ a + (b + x) + c
    e = solve-∀

  total-scale : ∀ n c (f : ℕ → ℕ) → total n (λ r → c * f r) ≡ c * total n f
  total-scale zero c f = sym (*-zeroʳ c)
  total-scale (suc n) c f = trans (cong (_+ c * f n) (total-scale n c f)) (sym (*-distribˡ-+ c _ _))

  start : ∀ r₀ n → r₀ < n → total n (A r₀ zero) ≡ 1
  start r₀ (suc n) r₀<sn with n ≟ r₀
  ... | yes refl = trans (cong (_+ 1) (none n ≤-refl)) refl
    where
    none : ∀ k → k ≤ n → total k (A n zero) ≡ 0
    none zero _ = refl
    none (suc k) k<n with k ≟ n
    ... | yes refl = ⊥-elim (<-irrefl refl k<n)
      where open import Data.Empty using (⊥-elim)
    ... | no _ = trans (+-identityʳ _) (none k (≤-trans (n≤1+n k) k<n))
  ... | no n≢r₀ = trans (+-identityʳ _) (start r₀ n (≤∧≢⇒< (≤-pred r₀<sn) (λ e → n≢r₀ (sym e))))

-- Σ_{r ≤ d} A_j(r) = q^(dj).
normalization : 1 ≤ q → ∀ r₀ → r₀ ≤ d → ∀ j → total (suc d) (A r₀ j) ≡ q ^ (d * j)
normalization q≥1 r₀ r₀≤d zero = trans (start r₀ (suc d) (s≤s r₀≤d)) (cong (q ^_) (sym (*-zeroʳ d)))
normalization q≥1 r₀ r₀≤d (suc j) = begin
  total (suc d) (A r₀ (suc j))
    ≡⟨ bottom d (A r₀ (suc j)) ⟩
  A r₀ j 0 + total d (λ r → A r₀ (suc j) (suc r))
    ≡⟨ telescope q≥1 (A r₀ j) d ≤-refl ⟩
  total d (λ r → q ^ d * A r₀ j r) + q ^ d * A r₀ j d
    ≡⟨ cong (_+ q ^ d * A r₀ j d) (total-scale d (q ^ d) (A r₀ j)) ⟩
  q ^ d * total d (A r₀ j) + q ^ d * A r₀ j d
    ≡⟨ sym (*-distribˡ-+ (q ^ d) _ _) ⟩
  q ^ d * total (suc d) (A r₀ j)
    ≡⟨ cong (q ^ d *_) (normalization q≥1 r₀ r₀≤d j) ⟩
  q ^ d * q ^ (d * j)
    ≡⟨ sym (^-distribˡ-+-* q d (d * j)) ⟩
  q ^ (d + d * j)
    ≡⟨ cong (q ^_) (sym (*-suc d j)) ⟩
  q ^ (d * suc j) ∎
  where open ≡-Reasoning

------------------------------------------------------------------------
-- Closed form from rank 0

open import Combinatorics.QBinomial +-*-commutativeSemiring q using (binom; binom-zero)

-- ∏_{i<r} (q^d − q^i): ordered choices of r independent vectors.
falling : ℕ → ℕ
falling zero = 1
falling (suc r) = falling r * (q ^ d ∸ q ^ r)

-- A_j(r) = [j, r]_q · ∏_{i<r} (q^d − q^i) when starting from rank 0.
closed : ∀ j r → A 0 j r ≡ binom j r * falling r
closed zero zero = refl
closed zero (suc r) = refl
closed (suc j) zero = trans (closed j zero) (cong (_* 1) (trans (binom-zero j) (sym (binom-zero (suc j)))))
closed (suc j) (suc r) = trans (cong₂ (λ a b → q ^ suc r * a + (q ^ d ∸ q ^ r) * b) (closed j (suc r)) (closed j r))
  (trans (e (q ^ suc r) (binom j (suc r)) (falling r) (q ^ d ∸ q ^ r) (binom j r))
    (cong (λ t → (binom j r + t * binom j (suc r)) * (falling r * (q ^ d ∸ q ^ r))) (sym (powers (suc r)))))
  where
  open import Algebra.Properties.Semiring.Exp +-*-semiring renaming (_^_ to _^ᴬ_)
  powers : ∀ n → q ^ᴬ n ≡ q ^ n
  powers zero = refl
  powers (suc n) = cong (q *_) (powers n)
  e : ∀ s b f x b′ → s * (b * (f * x)) + x * (b′ * f) ≡ (b′ + s * b) * (f * x)
  e = solve-∀
